//! Graph-slice conservation on an exact shear and a separate similarity scaling test.
type Point = [f64; 3]; // s, x, y

fn diff(p: Point, i: usize, h: f64, f: impl Fn(Point) -> f64) -> f64 {
    let (mut l, mut r) = (p, p);
    l[i] -= h;
    r[i] += h;
    (f(r) - f(l)) / (2. * h)
}

fn clock([s, x, y]: Point) -> f64 {
    s + 0.18 * s * x.sin() * y.cos()
}

// Unit viscosity, zero pressure, u=(exp(-t) cos y,0,0).
// Each row has density, x and y flux, and production.
fn law(p: Point, row: usize) -> [f64; 4] {
    let t = clock(p);
    let u = (-t).exp() * p[2].cos();
    let uy = -(-t).exp() * p[2].sin();
    match row {
        0 => [1., u, 0., 0.],
        1 => [u, u * u, -uy, 0.],
        2 => [0.5 * u * u, 0.5 * u * u * u, -u * uy, -uy * uy],
        _ => unreachable!(),
    }
}

fn residual(p: Point, row: usize, h: f64, correct: bool) -> f64 {
    let density = |z| {
        let [rho, fx, fy, _] = law(z, row);
        if correct {
            rho - diff(z, 1, h, clock) * fx - diff(z, 2, h, clock) * fy
        } else {
            rho
        }
    };
    let mut r = diff(p, 0, h, density) - diff(p, 0, h, clock) * law(p, row)[3];
    for i in 1..=2 {
        r += diff(p, i, h, |z| diff(z, 0, h, clock) * law(z, row)[i]);
    }
    r
}

fn scan(row: usize, h: f64, correct: bool) -> f64 {
    let mut worst = 0.0_f64;
    for s in [0.25, 0.75, 1.25] {
        for i in 0..16 {
            for j in 0..16 {
                let p = [
                    s,
                    i as f64 * std::f64::consts::TAU / 16.,
                    j as f64 * std::f64::consts::TAU / 16.,
                ];
                worst = worst.max(residual(p, row, h, correct).abs());
            }
        }
    }
    worst
}
fn main() {
    println!("law,step,naive,corrected");
    for (i, name) in ["mass", "momentum_x", "energy"].iter().enumerate() {
        for h in [0.02, 0.01, 0.005, 0.0025, 0.00125] {
            println!(
                "{name},{h},{:.12e},{:.12e}",
                scan(i, h, false),
                scan(i, h, true)
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn restores_all_three_laws() {
        for i in 0..3 {
            let coarse = scan(i, 0.01, true);
            let fine = scan(i, 0.005, true);
            assert!(fine < 0.27 * coarse && fine < 0.0001);
            assert!(scan(i, 0.005, false) > 0.01);
        }
    }
    #[test]
    fn scale_thresholds() {
        for n in 0..=30 {
            let r = 2f64.powi(-n);
            let u = 1. / r;
            let mass = 1. - (0.25 * r) * u;
            let v = |q: f64| q * u / mass;
            assert_eq!(mass, 0.75);
            assert_eq!(v(r), 4. / 3.);
            assert_eq!(v(r * r) / r, 4. / 3.);
            assert_eq!(v(r) / r, (4. / 3.) / r);
        }
    }
}
