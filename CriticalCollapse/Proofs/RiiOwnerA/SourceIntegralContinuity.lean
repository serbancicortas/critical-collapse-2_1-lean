module

public import CriticalCollapse.Proofs.RiiOwnerA.CurvilinearContinuity
public import CriticalCollapse.Proofs.Riia291.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riia291

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): continuity of the three
literal integration operators on a source-past chart set, including its
matching-curve boundary. -/
theorem regionII_integrals_continuous {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ regionIIV n c Λ uIn)
    (hpast : ∀ p ∈ S, regionIIRect n c Λ uIn p.1 p.2 ⊆ S)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun p => ∫ W in coordV n (vCurve c Λ p.1)..p.2, f (p.1, W)) S ∧
    ContinuousOn (fun p => ∫ t in p.1..uCurve c Λ (-|p.2| ^ (2 * n)), f (t, p.2)) S ∧
    ContinuousOn (fun p => regionIntegral n c Λ p.1 p.2 f) S := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨K, hK, hVC⟩ := SmallB151.VC_eq_neg n hn1 c hc Λ hΛ
  have hγ : Continuous (fun t => coordV n (vCurve c Λ t)) := by
    simp_rw [hVC]
    exact SmallB151.continuous_negPow (SmallB151.two_sub_alphaC_mem n hn c hc).1.le
  have hc0 : 0 < c ^ 2 := by
    rw [hc]
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  have hden : 0 < c ^ 2 + alphaC c := by dsimp [alphaC]; positivity
  have hχ0 : Continuous (uCurve c Λ) := by
    unfold uCurve
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (div_nonneg hc0.le hden.le)))).neg
  have hχ : Continuous (fun V : ℝ => uCurve c Λ (-|V| ^ (2 * n))) :=
    hχ0.comp (by fun_prop)
  have horder (p : ℝ × ℝ) (hp : p ∈ S) : p.1 ≤ uCurve c Λ (-|p.2| ^ (2 * n)) := by
    have H := Eii303.regionIIRect_uC_bounds hn hc hΛ (hS hp)
      (show p.2 ∈ Icc (coordV n (vCurve c Λ p.1)) p.2 from
        ⟨((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 (hS hp)).2.2.1, le_rfl⟩)
    exact H.1
  have hrow (p : ℝ × ℝ) (hp : p ∈ S)
      (t : ℝ) (ht : t ∈ Icc p.1 (uCurve c Λ (-|p.2| ^ (2 * n)))) :
      coordV n (vCurve c Λ t) ≤ p.2 := by
    have hle := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 (hS hp)).2.2.1
    rcases lt_or_eq_of_le hle with hnd | hdeg
    · have H := SmallB151.regionIIRect_geometry hn hc hΛ (hS hp) hnd
      have htP := H.2.2.2.1 p.2
        (by rw [uIcc_of_le hle]; exact ⟨hle, le_rfl⟩) t
        (by rwa [uIcc_of_le (horder p hp)])
      exact htP.2.2.2.1.trans htP.2.2.2.2
    · have hz := (SmallB151.regionIIRect_degenerate hn hc hΛ (hS hp) hdeg).2
      have ht' : t = p.1 := by rw [hz] at ht; exact le_antisymm ht.2 ht.1
      simpa only [ht'] using hle
  apply curvilinear_integrals_continuous hγ hχ horder hrow ?_ hf
  intro p hp t ht W hW
  apply hpast p hp
  rw [SmallB151.regionIIRect_eq hn1 hΛ.ne (hS hp)]
  exact ⟨ht.1, ht.2, hW.1, hW.2⟩

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): the two actual normalized
energy functionals are continuous on a chart-past set. Their derivatives are
taken within the ambient classical solution chart, as in the source. -/
theorem energy_bootstrap_functionals_continuous {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {Q S : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (hSQ : S ⊆ Q) (hS : S ⊆ regionIIV n c Λ uIn)
    (hpast : ∀ p ∈ S, regionIIRect n c Λ uIn p.1 p.2 ⊆ S)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Q) (δ₁ δ₂ : ℝ) :
    ContinuousOn (fun p => |p.1| ^ (-δ₁) *
      ((∫ W in coordV n (vCurve c Λ p.1)..p.2, partialV Q ψ (p.1, W) ^ 2) +
        regionIntegral n c Λ p.1 p.2 (fun q => |q.1|⁻¹ * partialV Q ψ q ^ 2))) S ∧
    ContinuousOn (fun p => |p.1| ^ (-δ₂) *
      (∫ t in p.1..uCurve c Λ (-|p.2| ^ (2 * n)), |t| ^ (c ^ 2) * partialU Q ψ (t, p.2) ^ 2)) S := by
  have hu (p : ℝ × ℝ) (hp : p ∈ S) : p.1 < 0 :=
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 (hS hp)).2.1
  have hU := (contDiffOn_partialU (n := 1) hψ hQ).continuousOn.mono hSQ
  have hV := (contDiffOn_partialV (n := 1) hψ hQ).continuousOn.mono hSQ
  have hw (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ a) S :=
    Rii283.Bulk.power_fst_continuous hu a
  have hi : ContinuousOn (fun p : ℝ × ℝ => |p.1|⁻¹) S :=
    continuousOn_fst.abs.inv₀ (fun p hp => (abs_pos.mpr (hu p hp).ne).ne')
  have H1 := regionII_integrals_continuous hn hc hΛ hS hpast (hV.pow 2)
  have H2 := regionII_integrals_continuous hn hc hΛ hS hpast (hi.mul (hV.pow 2))
  have H3 := regionII_integrals_continuous hn hc hΛ hS hpast ((hw (c ^ 2)).mul (hU.pow 2))
  exact ⟨(hw (-δ₁)).mul (H1.1.add H2.2.2), (hw (-δ₂)).mul H3.2.1⟩

end CriticalCollapse.RiiOwnerA
