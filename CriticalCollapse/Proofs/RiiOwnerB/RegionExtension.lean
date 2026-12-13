module

public import CriticalCollapse.Proofs.RiiOwnerB.GraphExtension
public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Section4.ConeC0Minus

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph nodes RII-C0B, RII-DUPHI and RII-C0X (RII-MAIN-GAPS §5.1):
the frozen Region II carrier is precisely a strip under the continuous negative
matching curve, and C0-minus is its missing top edge. -/
theorem regionIIV_strip_geometry {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) :
    let S := Ico uIn (0 : ℝ)
    let b : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
    ContinuousOn b S ∧ (∀ u ∈ S, b u < 0) ∧
      (∃ M : ℝ, ∀ u ∈ S, |b u| ≤ M) ∧
      regionIIV n c Λ uIn = {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0} ∧
      regionIIV n c Λ uIn ∪ coneC0Minus uIn = {p | p.1 ∈ S ∧ p.2 ∈ Icc (b p.1) 0} := by
  intro S b
  obtain ⟨K, hK, hKb⟩ := SmallB151.VC_eq_neg n (by omega) c hc Λ hΛ
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  have hbeq : b = fun u => -(K * |u| ^ (2 - alphaC c)) := funext hKb
  have hb : ContinuousOn b S := by
    rw [hbeq]
    exact (SmallB151.continuous_negPow hβ.1.le).continuousOn
  have hbneg : ∀ u ∈ S, b u < 0 := by
    intro u hu
    rw [hbeq]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _))
  have hbM : ∀ u ∈ S, |b u| ≤ K * |uIn| ^ (2 - alphaC c) := by
    intro u hu
    rw [hbeq, abs_neg, abs_of_nonneg (by positivity : 0 ≤ K * |u| ^ (2 - alphaC c))]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.rpow_le_rpow (abs_nonneg _) _ hβ.1.le
    rw [abs_of_neg hu.2, abs_of_neg (hu.1.trans_lt hu.2)]
    linarith [hu.1]
  have hP : regionIIV n c Λ uIn = {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0} := by
    ext p
    rw [SmallB151.regionIIV_iff (by omega : 1 ≤ n)]
    change (uIn ≤ p.1 ∧ p.1 < 0 ∧ b p.1 ≤ p.2 ∧ p.2 < 0) ↔
      ((uIn ≤ p.1 ∧ p.1 < 0) ∧ b p.1 ≤ p.2 ∧ p.2 < 0)
    tauto
  refine ⟨hb, hbneg, ⟨_, hbM⟩, hP, ?_⟩
  rw [hP]
  ext p
  constructor
  · rintro (hp | hp)
    · exact ⟨hp.1, hp.2.1, hp.2.2.le⟩
    · exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2.symm ▸ (hbneg p.1 ⟨hp.1, hp.2.1⟩).le, hp.2.2.le⟩
  · rintro ⟨hu, hV⟩
    rcases lt_or_eq_of_le hV.2 with hv | hv
    · exact Or.inl ⟨hu, hV.1, hv⟩
    · exact Or.inr ⟨hu.1, hu.2, hv⟩

/-- Graph nodes RII-C0X and the lapse/scalar extension steps
(RII-MAIN-GAPS §5.1): a bounded weighted vertical derivative gives one joint
continuous extension. The positive weight may tend to zero at the excluded
vertex; it need only depend continuously on u. -/
theorem regionII_extension_of_weighted_derivative {n : ℕ} (hn : 4 ≤ n) {c Λ uIn L : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {F : ℝ × ℝ → ℝ} {W : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (regionIIV n c Λ uIn))
    (hW : ContinuousOn W (Ico uIn 0)) (hWpos : ∀ u ∈ Ico uIn 0, 0 < W u)
    (hL : 0 ≤ L)
    (hbound : ∀ p ∈ regionIIV n c Λ uIn,
      |W p.1 * partialV (regionIIV n c Λ uIn) F p| ≤ L) :
    ∃ F₀ : ℝ × ℝ → ℝ,
      ContinuousOn F₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F₀ F (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let S := Ico uIn (0 : ℝ)
  let b : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
  obtain ⟨hb, hbneg, ⟨M, hbM⟩, hP, hQ⟩ := regionIIV_strip_geometry hn hc hΛ (uIn := uIn)
  change P = {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0} at hP
  change Q = {p | p.1 ∈ S ∧ p.2 ∈ Icc (b p.1) 0} at hQ
  have hfstP : MapsTo Prod.fst P S := by
    intro p hp
    rw [hP] at hp
    exact hp.1
  have hfstQ : MapsTo Prod.fst Q S := by
    intro p hp
    rw [hQ] at hp
    exact hp.1
  have hfw : ContinuousOn (fun p => W p.1 * F p) P :=
    (hW.comp continuous_fst.continuousOn hfstP).mul hF.continuousOn
  have hslice (u : ℝ) (hu : u ∈ S) (V : ℝ) (hV : V ∈ Ico (b u) 0) :
      HasDerivWithinAt (fun Z => W u * F (u, Z))
        (W u * partialV P F (u, V)) (Ico (b u) 0) V := by
    have hmap : MapsTo (fun Z => (u, Z)) (Ico (b u) 0) P := by
      intro Z hZ
      rw [hP]
      exact ⟨hu, hZ⟩
    have HD := ((hF.differentiableOn (by norm_num)) _ (hmap hV)).hasFDerivWithinAt.comp_hasDerivWithinAt V
      ((hasDerivAt_const V u).prodMk (hasDerivAt_id V)).hasDerivWithinAt hmap
    have HD' : HasDerivWithinAt (fun Z => F (u, Z)) (partialV P F (u, V)) (Ico (b u) 0) V := by
      simpa only [Function.comp_def, partialV] using HD
    exact HD'.const_mul (W u)
  obtain ⟨G, hG, eG⟩ := graphExtension_of_derivative_bound hb hbneg hbM hL
    (by rwa [← hP]) hslice (fun p hu hV => hbound p (by change p ∈ P; rw [hP]; exact ⟨hu, hV⟩))
  have hGQ : ContinuousOn G Q := by rwa [← hQ] at hG
  have eGP : EqOn G (fun p => W p.1 * F p) P := by rwa [← hP] at eG
  refine ⟨fun p => G p / W p.1,
    hGQ.div (hW.comp continuous_fst.continuousOn hfstQ)
      (fun p hp => (hWpos _ (hfstQ hp)).ne'), ?_⟩
  intro p hp
  change G p / W p.1 = F p
  rw [eGP hp]
  exact mul_div_cancel_left₀ (F p) (hWpos _ (hfstP hp)).ne'

end CriticalCollapse.RiiOwnerB
