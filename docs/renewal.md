# What happens at a crucial event?

The paper's §§4.8–4.9 suggest a useful separation. First specify the clock $N(t)$. Then specify the operation performed by an event. Finally choose when observation starts. These choices can be varied independently.

## From Eq. 36 to Eq. 44

For a freshly prepared renewal process, let $\psi$ be the waiting density, $S$ the survivor, and $p_n(t)=\Pr(N(t)=n)$. For $n>0$ the last renewal decomposition is $p_n=\psi^{*n}*S$. Include $p_0=S$ via the zero-fold convolution at time zero. A scalar mode multiplied by $z$ on each event has mean

$$
G_z(t)=\sum_{n\ge0}p_n(t)z^n
= S(t)+z\int_0^t\psi(v)G_z(t-v)\,dv.
$$

With $z=\exp(-\gamma+i\omega)$ this is the process in Eq. 36. The specific example uses $\gamma=.04$, $\omega=\pi/4$ radians per event. A two-state stochastic matrix has a real difference eigenvalue, so it cannot by itself represent a general complex rotation.

For a symmetric binary update with equal stationary weights the general form is

$$
M_z=\frac12\begin{pmatrix}1+z&1-z\\1-z&1+z\end{pmatrix},
\qquad -1\le z\le1.
$$

The sum of the two probabilities is preserved and their difference is multiplied by $z$. For a balanced ±1 signal, with the timing process independent of the sign transitions, the two-time product conditional on $n$ intervening events has expectation $z^n$. At $z=0$ the sign is independently redrawn. At $z=-1$ every event reverses it. The first rule hides half the events from a sign-change detector on average. The second exposes every event at perfect resolution. Both are useful experimental controls.

## A normalization check

With probability columns and the sign in Eq. 40, take

$$
K=\frac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

Equation 44 on p. 8 identifies $M$ with $K$. Its columns sum to zero and $K^2=K$. For any normalized initial column, the total mass of $\sum_n p_n(t)K^n P(0)$ is exactly $p_0(t)$. For instance, with a fair initial state every positive-event term vanishes. This is specific to interpreting that expression as unconditional state probabilities, as in Eqs. 41–42. A signed contrast is allowed to have zero mass.

Let $u=\widehat\psi(s)$ for $s>0$. The renewal transform is $(1-u)(I-uM)^{-1}/s$. Its inverse operator is

$$
sI+\frac{su}{1-u}(I-M).
$$

Thus, if Eq. 46 supplies $\widehat\Phi=su/(1-u)$, Eq. 40 calls for $K=I-M$. With the printed normalization this gives $M_0=I-K$, the fair redraw. A flip gives $I-M_{-1}=2K$. Compare [Allegrini et al. (2003), Eqs. 7–9](https://arxiv.org/pdf/cond-mat/0304506#page=3), where the exchange matrix and the unhalved relaxation matrix are distinct. One can move the factor of two into the scalar kernel if one also changes the convention.

The distinction can involve which events are being counted. This is the distinction in [Allegrini et al. (2005), Eq. 20](https://arxiv.org/pdf/cond-mat/0409600#page=5). If a fresh sign is chosen at every latent renewal, the wait until a **visible change** is a geometric sum of latent waits. Its Laplace transform is

$$
v=\sum_{k\ge1}2^{-k}u^k=\frac{u}{2-u}.
$$

Then $2sv/(1-v)=su/(1-u)$. A forced flip on the visible clock and a fair redraw on the latent clock can be descriptions of precisely the same observed binary process. A fit to the sign trace alone cannot decide which waiting law was used. **What does $\psi$ count in the experiment?** Independent evidence for an event that leaves the sign unchanged would help distinguish the two clocks.

This is a question about the event convention in the representation. It requires no change in the measured EEG values. The Lean file proves the mass checks and scalar resolvent identity under stated algebraic conditions. Lean also verifies the geometric series and the equality of kernel factors. The probability assumptions and transform conventions are set out here.

## Age matters even for the same mode

In the numerical example $S(t)=(1+t)^{1-\mu}$ at integer lags $t\ge0$. Waits have mass $f(j)=S(j-1)-S(j)$ for integers $j\ge1$. This is the continuous Lomax wait rounded up, with strictly positive increments. Define $U(0)=1$ and $U(t)=\sum_{j=1}^t f(j)U(t-j)$. For age $a$ measured from preparation,

$$
A(a,t)=\Pr[N(a+t)=N(a)]=\sum_{s=0}^{a} U(s)S(a+t-s).
$$

Sum instead on the first event after $a$ to obtain the full aged mode

$$
G_z(a,t)=A(a,t)+z\sum_{j=1}^t
\left[\sum_{s=0}^{a}U(s)f(a+j-s)\right]G_z(0,t-j).
$$

Age $a$ does not imply that a single interval already lasted $a$ bins. Conditioning on that special case would give $S(a+t)/S(a)$. This matters when comparing Eqs. 47–49 with a newly initialized experiment.

For a fair redraw, $G_0=A$. If per-bin renewal probability $U(s)$ tends to zero as in the aging regime, the union bound gives

$$
0\le1-A(a,t)\le\sum_{j=1}^{t}U(a+j)\longrightarrow0
$$

at **fixed lag** as age grows. So this ordinary infinite-mean renewal example has a degenerate fixed-lag old-age limit. A nonconstant lag power such as Eq. 49 requires specifying the preparation, normalization, observable or joint scaling of age and lag. The example makes no general assertion about other preparations. The more familiar finite-mean stationary forward-recurrence survivor weights long waits and decays as $t^{2-\mu}$ for a power tail with $\mu>2$. See [Schulz, Barkai & Metzler (2014)](https://doi.org/10.1103/PhysRevX.4.011028).

The [implementation](../src/main.rs) compares recursion against all renewal compositions up to 16 bins, a deterministic one-bin clock and a geometric memoryless control. The [Lean result](../lean/Registration.lean) `fixed_lag` assumes the union bound and decay of intensity and proves the limit. The finite-age computation models the sign correlation in Eq. 47. The lagged waiting-time correlation in Fig. 2 is a separate statistic.
