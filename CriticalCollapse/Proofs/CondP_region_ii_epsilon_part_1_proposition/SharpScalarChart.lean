module

/- Characteristic scalar comparison for Proposition 6.4, adapted from CondIIF_PHI/Chart.lean. -/

public import CriticalCollapse.Proofs.MiscBGB.FirstStripDomain
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap

@[expose] public section
namespace CriticalCollapse.Cond.ScalarTransport

open Set B0 Elem NCData DoubleNull MiscBGB

theorem firstStrip_eq_physical {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) (hc : cEps c ε ≠ 0) :
    RrChainC.firstStrip c Λ uIn ε =
      {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps ε) ∧
        vCurveEps c Λ ε p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Λ ε (uEps ε)} := by
  have hneg := vCurveEps_neg c Λ ε _ hΛ hc (uEps_neg hε)
  ext p
  constructor
  · intro hp
    exact ⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2.1,hp.2⟩
  · intro hp
    exact ⟨⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2.trans hneg.le⟩,hp.2.2⟩

theorem firstStrip_eq_common {n : ℕ} {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) (hc : cEps c ε ≠ 0) :
    EpsChainB.firstStripV n c Λ uIn ε =
      firstStripCommonDomain n c Λ ε uIn := by
  change toUV n '' RrChainC.firstStrip c Λ uIn ε = _
  rw [firstStrip_eq_physical hΛ hε hc]
  rfl

noncomputable def inversePower (n : ℕ) (p : ℝ × ℝ) :=
  (p.1, b0vOfV n p.2)

noncomputable def inverseJacobian (n : ℕ) (V : ℝ) :=
  2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1)

theorem powerReparam {n : ℕ} (hn : 4 ≤ n) (m : ℕ) {D : Set (ℝ × ℝ)}
    (hneg : ∀ p ∈ D, p.2 < 0) :
    IsNullReparam m id id (b0Vchart n) (b0vOfV n)
      univ univ (Iio 0) (Iio 0) D (toUV n '' D) := by
  have hid : IsIncrDiffeoOn m (id : ℝ → ℝ) id univ univ :=
    ⟨ordConnected_univ,ordConnected_univ,⟨0,mem_univ _,1,mem_univ _,by norm_num⟩,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  exact ⟨hid,background_power_chart m hn,fun p hp => ⟨mem_univ _,hneg p hp⟩,rfl⟩

theorem inversePower_toUV {n : ℕ} (hn : 4 ≤ n) {p : ℝ × ℝ}
    (hp : p.2 < 0) : inversePower n (toUV n p) = p :=
  Prod.ext rfl ((background_power_chart 2 hn).leftInvOn hp)

theorem powerChart_partials {n : ℕ} (hn : 4 ≤ n) {D T : Set (ℝ × ℝ)}
    {f F : ℝ × ℝ → ℝ} (hneg : ∀ p ∈ D, p.2 < 0)
    (hD : UniqueDiffOn ℝ D) (hT : UniqueDiffOn ℝ T) (hsub : T ⊆ toUV n '' D)
    (hrel : ∀ q ∈ D, F (toUV n q) = f q)
    (hf : ContDiffOn ℝ 1 f D) (hF : DifferentiableOn ℝ F (toUV n '' D))
    {p : ℝ × ℝ} (hp : toUV n p ∈ T) (hpD : p ∈ D) :
    partialU T F (toUV n p) = partialU D f p ∧
    partialV T F (toUV n p) = inverseJacobian n (toUV n p).2 * partialV D f p := by
  have e := partials_r_of_reparam (powerReparam hn 3 hneg) (by norm_num)
    hD hf hrel hpD
  have hd := hF _ (hsub hp)
  have hJ := background_inverse_power_jacobian n (b0Vchart_neg (n := n) (hneg _ hpD))
  exact ⟨(Model2.partialU_subset hsub hT hp hd).trans
      (by simpa only [toUV,id_eq,derivWithin_univ,deriv_id',one_mul] using e.1),
    (Model2.partialV_subset hsub hT hp hd).trans
      (by simpa only [toUV,inverseJacobian,id_eq,hJ] using e.2)⟩

theorem powerChart_solution {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} (hneg : ∀ p ∈ D, p.2 < 0)
    (hsol : IsDoubleNullSolution 2 Λ D O r φ) :
    IsDoubleNullSolution 2 Λ (toUV n '' D)
      (fun p => O (inversePower n p) * derivWithin (b0vOfV n) (Iio 0) p.2)
      (r ∘ inversePower n) (φ ∘ inversePower n) := by
  let rep := powerReparam hn 3 hneg
  let O' := fun p => O (inversePower n p) * derivWithin (b0vOfV n) (Iio 0) p.2
  have hr : ∀ p ∈ D, (r ∘ inversePower n) (id p.1,b0Vchart n p.2) = r p :=
    fun p hp => congrArg r (inversePower_toUV hn (hneg p hp))
  have hφ : ∀ p ∈ D, (φ ∘ inversePower n) (id p.1,b0Vchart n p.2) = φ p :=
    fun p hp => congrArg φ (inversePower_toUV hn (hneg p hp))
  apply (isDoubleNullSolution_reparam_iff rep hr hφ (Ω2 := O') (Ω2b := O) ?_).2 hsol
  intro p hp
  change O (inversePower n (toUV n p)) * derivWithin (b0vOfV n) (Iio 0) (b0Vchart n p.2) = _
  have chart := background_power_chart 3 hn
  rw [inversePower_toUV hn (hneg p hp),
      chart.derivWithin_inv_eq (by norm_num) (chart.mapsTo (hneg p hp)),
      chart.leftInvOn (hneg p hp)]
  simp only [derivWithin_univ,deriv_id',one_mul,div_eq_mul_inv]

end CriticalCollapse.Cond.ScalarTransport
