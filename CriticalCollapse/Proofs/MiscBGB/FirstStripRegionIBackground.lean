module

public import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData Ri211 Gt36

/-- RR-63-C to IIF-R (RR-63A-CLOSE §7 and II-F-CLOSE §3.1).
The landed background supplies the two domain inclusions, unique
differentiation on enlarged Region I, and positivity of the ambient
physical Bondi coefficient there. The cutoffs precede the cone and
epsilon. Positivity also holds at the centre, where the area radius
itself vanishes. -/
theorem firstStrip_regionI_background_geometry {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U E : ℝ, 0 < U ∧ U ≤ bgSourceCutoff hn hΛ ∧ 0 < E ∧ E ≤ 1/16 ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ eps, 0 < eps → eps ≤ E →
        let c := b0c n
        let G := regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn
        let D := b0D uIn
        let O := bgSourceLapse hn hΛ uIn
        let r := bgSourceRadius hn hΛ uIn
        let phi := bgSourceScalar hn hΛ uIn
        regionIEps uIn (Elem.uEps eps) c Λ eps ⊆ G ∧
        G ⊆ D ∧ UniqueDiffOn ℝ G ∧
        DifferentiableOn ℝ r D ∧ DifferentiableOn ℝ phi D ∧
        ∀ p ∈ G, 0 < bondiGamma D O r p := by
  obtain ⟨_,_,_,_,UI,hUI,_,hUIS,E,hE,hE16,hInc,_⟩ := u9Bg hn hΛ
  obtain ⟨_,_,UB,hUB,_,_,hBounds⟩ := bgSource_regionI_bounds hn hΛ
  let U := min UI (min UB (u9SourceCutoff hn hΛ))
  have hUU := (min_le_left UI (min UB (u9SourceCutoff hn hΛ))).trans hUIS
  refine ⟨U,E,lt_min hUI (lt_min hUB (u9SourceCutoff_spec hn hΛ).1),hUU,hE,hE16,?_⟩
  intro uIn hu eps he heE c G D O r phi
  have hAbs : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUU).trans hu.1,hu.2⟩
  have hPar := u9Source_parameter (Lambda := Λ) hn (b0Par_c_sq n hn)
  have hSel := u9Source_spec hn hΛ hPar hu.2
    (hAbs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hSol := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
  have hGD : G ⊆ D := bgSource_regionI_subset hn hΛ uIn
  have hG : UniqueDiffOn ℝ G := (hSel.1 2 le_rfl).2.1
  have hr : DifferentiableOn ℝ r D := hSol.2.2.2.1.differentiableOn (by norm_num)
  have hphi : DifferentiableOn ℝ phi D := hSol.2.2.2.2.1.differentiableOn (by norm_num)
  refine ⟨hInc eps uIn he heE (hAbs.trans (min_le_left _ _)),hGD,hG,hr,hphi,?_⟩
  intro p hp
  have hrLo := (hBounds uIn hu.2
    (hAbs.trans ((min_le_right _ _).trans (min_le_left _ _))) p hp).1
  have hrEq := Model2.partialV_subset hGD hG hp (hr p (hGD hp))
  have hrv : 0 < partialV D r p := by linarith only [hrLo,hrEq]
  exact div_pos (hSol.2.2.2.2.2.1 p (hGD hp)) hrv

end CriticalCollapse.MiscBGB
