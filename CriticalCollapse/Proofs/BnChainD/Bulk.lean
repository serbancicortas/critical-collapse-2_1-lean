module

public import CriticalCollapse.Proofs.BnChainC.Transport

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC09-07, Gronwall comparison step
: two scalar transport solutions with nearby
coefficients, sources and initial values remain close on their whole
closed transport interval. The coefficient is the source's corrected
-r_xi/(2r); no derivative of the initial second jet is assumed. -/
theorem bnc0907_transport_difference {a b L K M δ : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hL : b-a ≤ L)
    {y z α β γ ζ : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (α t*y t+β t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (γ t*z t+ζ t) (Icc a b) t)
    (hα : ∀ t ∈ Icc a b, |α t| ≤ K)
    (hzbound : ∀ t ∈ Icc a b, |z t| ≤ M)
    (hcoef : ∀ t ∈ Icc a b, |α t-γ t| ≤ δ)
    (hsource : ∀ t ∈ Icc a b, |β t-ζ t| ≤ δ)
    (hinit : |y a-z a| ≤ δ) :
    ∀ t ∈ Icc a b, |y t-z t| ≤ gronwallBound δ K (δ*(M+1)) L := by
  apply BnChainC.bnc08_transport_bound hδ hK (by positivity) hL
    (y := fun t => y t-z t) (α := α)
    (β := fun t => (α t-γ t)*z t+(β t-ζ t))
  · intro t ht
    convert (hy t ht).sub (hz t ht) using 1; ring
  · exact hα
  · intro t ht
    calc
      |(α t-γ t)*z t+(β t-ζ t)| ≤ |α t-γ t| * |z t|+|β t-ζ t| := by
        simpa only [abs_mul] using abs_add_le ((α t-γ t)*z t) (β t-ζ t)
      _ ≤ δ*M+δ := add_le_add
        (mul_le_mul (hcoef t ht) (hzbound t ht) (abs_nonneg _) hδ) (hsource t ht)
      _ = δ*(M+1) := by ring
  · exact hinit

/-- Graph node BNC09-07, continuous dependence for the transported
second jet: uniform convergence of the ODE
coefficients and forcing and convergence of initial values imply
uniform convergence on the closed transport interval. This is the
sequential form needed for the bulk equicontinuity argument. -/
theorem bnc0907_transport_uniform {a b K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    {yn αn βn : ℕ → ℝ → ℝ} {y α β : ℝ → ℝ}
    (hyn : ∀ n, ∀ t ∈ Icc a b,
      HasDerivWithinAt (yn n) (αn n t*yn n t+βn n t) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (α t*y t+β t) (Icc a b) t)
    (hαbound : ∀ n, ∀ t ∈ Icc a b, |αn n t| ≤ K)
    (hybound : ∀ t ∈ Icc a b, |y t| ≤ M)
    (hα : TendstoUniformlyOn αn α atTop (Icc a b))
    (hβ : TendstoUniformlyOn βn β atTop (Icc a b))
    (hinit : Tendsto (fun n => yn n a) atTop (𝓝 (y a))) :
    TendstoUniformlyOn yn y atTop (Icc a b) := by
  have hc : ContinuousAt (fun δ : ℝ => gronwallBound δ K (δ*(M+1)) (b-a)) 0 := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  have hzero : gronwallBound 0 K (0*(M+1)) (b-a) = 0 := by
    simp only [zero_mul,gronwallBound_ε0_δ0]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc' := hc.eventually (eventually_lt_nhds (hzero ▸ hε))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hc'
  let d := δ/2
  have hdpos : 0 < d := by positivity
  have hdsmall : gronwallBound d K (d*(M+1)) (b-a) < ε :=
    hd (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hdpos]
      using (show d < δ by dsimp [d]; linarith))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hα d hdpos,
    Metric.tendstoUniformlyOn_iff.mp hβ d hdpos,
    Metric.tendsto_nhds.mp hinit d hdpos] with n hnα hnβ hninit t ht
  have hb := bnc0907_transport_difference hK hM hdpos.le le_rfl
    (hyn n) hy (hαbound n) hybound
    (fun s hs => by simpa only [Real.dist_eq,abs_sub_comm] using (hnα s hs).le)
    (fun s hs => by simpa only [Real.dist_eq,abs_sub_comm] using (hnβ s hs).le)
    (by simpa only [Real.dist_eq] using hninit.le) t ht
  rw [Real.dist_eq,abs_sub_comm]
  exact hb.trans_lt hdsmall

end CriticalCollapse.BnChainD
