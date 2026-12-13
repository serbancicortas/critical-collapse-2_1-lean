module

public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.BnChainB.CompactNegativePower
public import CriticalCollapse.Proofs.BnChainB.ComposedSideCharts

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull BnChainA
open scoped ContDiff

private theorem restrict_chart_jets {A B I J : Set ℝ} {f g : ℝ → ℝ}
    (h : IsIncrDiffeoOn 4 f g A B) (h' : IsIncrDiffeoOn 4 f g I J)
    (hI : I ⊆ A) (hJ : J ⊆ B) (j : ℕ) (hj : j ≤ 4) :
    EqOn (iteratedDerivWithin j f I) (iteratedDerivWithin j f A) I ∧
    EqOn (iteratedDerivWithin j g J) (iteratedDerivWithin j g B) J := by
  constructor
  · intro x hx
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hI h'.uniqueDiffOn h.uniqueDiffOn
      (h.contDiffOn.of_le (by exact_mod_cast hj)) hx]
  · intro x hx
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hJ h'.uniqueDiffOn' h.uniqueDiffOn'
      (h.contDiffOn_inv.of_le (by exact_mod_cast hj)) hx]

private theorem restrict_chart {A B : Set ℝ} {χ χi : ℝ → ℝ}
    (h : IsIncrDiffeoOn 4 χ χi A B) {a b : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) :
    IsIncrDiffeoOn 4 χ χi (Icc a b) (Icc (χ a) (χ b)) := by
  have hI : Icc a b ⊆ A := fun _ hv => h.ordConnected.out ha hb hv
  have hJ : Icc (χ a) (χ b) ⊆ B :=
    fun _ hz => h.ordConnected'.out (h.mapsTo ha) (h.mapsTo hb) hz
  have hmap : MapsTo χ (Icc a b) (Icc (χ a) (χ b)) := fun v hv =>
    ⟨h.strictMonoOn.monotoneOn ha (hI hv) hv.1,
      h.strictMonoOn.monotoneOn (hI hv) hb hv.2⟩
  have hi : MapsTo χi (Icc (χ a) (χ b)) (Icc a b) := by
    intro z hz
    have hma := h.symm.strictMonoOn.monotoneOn (h.mapsTo ha) (hJ hz) hz.1
    have hmb := h.symm.strictMonoOn.monotoneOn (hJ hz) (h.mapsTo hb) hz.2
    rw [h.leftInvOn ha] at hma
    rw [h.leftInvOn hb] at hmb
    exact ⟨hma,hmb⟩
  exact ⟨ordConnected_Icc,ordConnected_Icc,
    ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩,hmap,hi,
    fun _ hv => h.leftInvOn (hI hv),fun _ hz => h.rightInvOn (hJ hz),
    h.contDiffOn.mono hI,h.contDiffOn_inv.mono hJ,h.strictMonoOn.mono hI⟩

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5).
Use the actual BNC outgoing chart on a compact negative physical band.
On either closed first-strip side, passing from the common coordinate
through the physical and power coordinates to the corrected integral
chart preserves the uniform C4 bounds, including the inverse and lapse
Jacobian. This is the coordinate estimate used before field jet transfer. -/
theorem bncdCH_common_to_first_strip_chart {n : ℕ} (hn : 1 ≤ n)
    {vStar A B : ℝ} (hvStar : vStar < 0) (hAB : A < B) (hB : B < 0)
    {M : Set ℝ} (hM : IsCompact M) (hMpos : M ⊆ Ioi (0 : ℝ))
    (K : ℝ) (hK : 1 ≤ K) :
    let χ := bnc01CommonCoordinate n vStar ∘ B0.b0Vchart n
    let χi := invFunOn χ (Icc A B)
    ∃ C ≥ 1, ∃ L > 0, ∀ m ∈ M, ∀ a b : ℝ, a < b → Icc a b ⊆ Icc A B →
      let p := fun v : ℝ => -(-v)^m
      let pi := fun V : ℝ => -(-V)^m⁻¹
      let I := Icc (χ a) (χ b)
      let P := Icc (p a) (p b)
      ∀ (F G : ℝ → ℝ) (S : Set ℝ), IsIncrDiffeoOn 4 F G P S →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ V ∈ P, |iteratedDerivWithin j F P V| ≤ K) ∧
        (∀ W ∈ S, |iteratedDerivWithin j G S W| ≤ K)) →
      (∀ V ∈ P, K⁻¹ ≤ derivWithin F P V) →
      let x := F ∘ (p ∘ χi)
      let xi := (χ ∘ pi) ∘ G
      IsIncrDiffeoOn 4 x xi I S ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ ξ ∈ I, |iteratedDerivWithin j x I ξ| ≤ C) ∧
        (∀ W ∈ S, |iteratedDerivWithin j xi S W| ≤ C)) ∧
      (∀ ξ ∈ I, C⁻¹ ≤ derivWithin x I ξ) ∧
      ContDiffOn ℝ 3 (fun ξ => Real.log (derivWithin x I ξ)) I ∧
      (∀ j : ℕ, j ≤ 3 → ∀ ξ ∈ I,
        |iteratedDerivWithin j (fun z => Real.log (derivWithin x I z)) I ξ| ≤ L) := by
  intro χ χi
  have negBand : Icc A B ⊆ Iio (0 : ℝ) := fun _ hv => hv.2.trans_lt hB
  have hGlob := bnc01_common_smooth hn hvStar
  have hPow := bnc01_power_chart hn
  have hχ : ContDiffOn ℝ 4 χ (Icc A B) :=
    (hGlob.1.of_le (by simp)).contDiffOn.comp
      (hPow.1.of_le (by simp) |>.mono negBand) (fun _ _ => mem_univ _)
  have hχPos (v : ℝ) (hv : v ∈ Icc A B) : 0 < derivWithin χ (Icc A B) v := by
    have hP : DifferentiableAt ℝ (B0.b0Vchart n) v :=
      ((hPow.1.differentiableOn (by simp)) v (negBand hv)).differentiableAt
        (isOpen_Iio.mem_nhds (negBand hv))
    have hG : DifferentiableAt ℝ (bnc01CommonCoordinate n vStar) (B0.b0Vchart n v) :=
      hGlob.1.differentiable (by simp) _
    rw [(hG.hasDerivAt.comp v hP.hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hAB v hv)]
    exact mul_pos (hGlob.2.2 _) (hPow.2 v (negBand hv))
  obtain ⟨hd,D,hD,dJet⟩ := bnc01_compact_diffeomorphism hAB hχ hχPos
  obtain ⟨E,hE,pChart⟩ := bncdCH_compact_negative_power hM isCompact_Icc hMpos negBand
  let V := max E D
  have hV : 1 ≤ V := hE.trans (le_max_left _ _)
  obtain ⟨Q,hQ,_,_,first⟩ := bncdCH_composed_closed_side V hV
  let W := max Q K
  have hW : 1 ≤ W := hQ.trans (le_max_left _ _)
  obtain ⟨C,hC,L,hL,second⟩ := bncdCH_composed_closed_side W hW
  refine ⟨C,hC,L,hL,?_⟩
  intro m hm a b hab hSub p pi I P F G S hF fJet fLow x xi
  have ha := hSub (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)
  have hb := hSub (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
  have hSide : IsIncrDiffeoOn 4 χ χi (Icc a b) I := restrict_chart hd ha hb hab
  have hI : I ⊆ Icc (χ A) (χ B) := fun _ hz =>
    hd.ordConnected'.out (hd.mapsTo ha) (hd.mapsTo hb) hz
  have hcJet (j : ℕ) (hj : j ≤ 4) :
      (∀ v ∈ Icc a b, |iteratedDerivWithin j χ (Icc a b) v| ≤ V) ∧
      ∀ ξ ∈ I, |iteratedDerivWithin j χi I ξ| ≤ V := by
    obtain ⟨hf,hg⟩ := restrict_chart_jets hd hSide hSub hI j hj
    exact ⟨fun v hv => (hf hv).symm ▸ ((dJet j hj).1 v (hSub hv)).trans (le_max_right _ _),
      fun z hz => (hg hz).symm ▸ ((dJet j hj).2 z (hI hz)).trans (le_max_right _ _)⟩
  have hcLow (z : ℝ) (hz : z ∈ I) : V⁻¹ ≤ derivWithin χi I z := by
    have hpos := hSide.derivWithin_pos (by norm_num) (hSide.mapsTo_inv hz)
    have hb' := (hcJet 1 (by norm_num)).1 (χi z) (hSide.mapsTo_inv hz)
    rw [iteratedDerivWithin_one,abs_of_pos hpos] at hb'
    rw [hSide.derivWithin_inv_eq (by norm_num) hz]
    exact (inv_le_inv₀ (zero_lt_one.trans_le hV) hpos).2 hb'
  obtain ⟨hp,pJet,pLow,_⟩ := pChart m hm a b hab hSub
  have pLow' (v : ℝ) (hv : v ∈ Icc a b) : V⁻¹ ≤ derivWithin p (Icc a b) v :=
    ((inv_le_inv₀ (zero_lt_one.trans_le hV) (zero_lt_one.trans_le hE)).2
      (le_max_left _ _)).trans (pLow v hv)
  obtain ⟨hMiddle,mJet,mLow,_,_⟩ := first I (Icc a b) P χi χ p pi hSide.symm hp
    (fun j _ hj => ⟨(hcJet j hj).2,(hcJet j hj).1,
      fun v hv => ((pJet j hj).1 v hv).trans (le_max_left _ _),
      fun z hz => ((pJet j hj).2 z hz).trans (le_max_left _ _)⟩) hcLow pLow'
  have hQW : W⁻¹ ≤ Q⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le hW) (zero_lt_one.trans_le hQ)).2 (le_max_left _ _)
  have hKW : W⁻¹ ≤ K⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le hW) (zero_lt_one.trans_le hK)).2 (le_max_right _ _)
  exact second I P S (p ∘ χi) (χ ∘ pi) F G hMiddle hF
    (fun j hj hj4 => ⟨fun z hz => ((mJet j hj hj4).1 z hz).trans (le_max_left _ _),
      fun z hz => ((mJet j hj hj4).2 z hz).trans (le_max_left _ _),
      fun z hz => ((fJet j hj hj4).1 z hz).trans (le_max_right _ _),
      fun z hz => ((fJet j hj hj4).2 z hz).trans (le_max_right _ _)⟩)
    (fun z hz => hQW.trans (mLow z hz)) (fun z hz => hKW.trans (fLow z hz))

end CriticalCollapse.BnChainB
