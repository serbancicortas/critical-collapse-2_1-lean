module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FullBackground
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.IncomingRange
public import CriticalCollapse.Proofs.BnChainA.CoordinateInverse
public import CriticalCollapse.Proofs.Mono.Monotone

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem

set_option autoImplicit false

/-- The paper-coordinate background cone ends at the open edge v = 0.
Its radius interval has the corresponding open endpoint, even though
the full background chart has additional outgoing labels. -/
theorem mainNoncollapsing_incomingPaperRange
    {n : ℕ} (hn : 1 ≤ n) {a V₀ Λ : ℝ} (ha : a < 0) (hV₀ : 0 ≤ V₀)
    {Ωb rb φb r : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hSlope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rb p)
    (hPaper : EqOn (rb ∘ toUV n) r (b0D a))
    (hCentre : r (a, a) = 0) :
    ∀ ρ : ℝ, (∃ v, (a, v) ∈ b0D a ∧ ρ = r (a, v)) ↔ ρ ∈ Ico 0 (rb (a, 0)) := by
  let L := b0VGamma n a
  let I := Icc L 0
  let R := fun V => rb (a, V)
  have hL : L < 0 := b0Vchart_neg ha
  have hMap : MapsTo (fun V : ℝ => (a, V)) I (b0P n a V₀) :=
    fun _ hV => ⟨le_rfl, ha, hV.1, hV.2.trans hV₀⟩
  have hDiff := hBg.2.2.2.1.differentiableOn (by norm_num)
  have hCont : ContinuousOn R I :=
    hDiff.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hMap
  have hMono : StrictMonoOn R I := by
    apply Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hCont
    intro V hV
    have hd := Bnc181.hasDerivWithinAt_slice_v (hDiff _ (hMap hV)) hMap
    rw [hd.derivWithin (uniqueDiffOn_Icc hL V hV)]
    exact hSlope _ (hMap hV)
  have hStart : R L = 0 := (hPaper (show (a, a) ∈ b0D a from ⟨le_rfl, le_rfl, ha⟩)).trans hCentre
  have h0 : (0 : ℝ) ∈ I := ⟨hL.le, le_rfl⟩
  have hLeft : L ∈ I := ⟨le_rfl, hL.le⟩
  intro ρ
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hV := b0Vchart_neg (n := n) hv.2.2
    have hVa : L ≤ b0Vchart n v := (b0Vchart_le_iff hn ha hv.2.2).2 hv.2.1
    have hEq : R (b0Vchart n v) = r (a, v) := hPaper hv
    rw [← hEq]
    exact ⟨hStart ▸ hMono.monotoneOn hLeft ⟨hVa, hV.le⟩ hVa, hMono ⟨hVa, hV.le⟩ h0 hV⟩
  · intro hρ
    have hImage := hCont.image_Icc_of_monotoneOn hL.le hMono.monotoneOn
    have hm : ρ ∈ R '' I := hImage.symm ▸
      (show ρ ∈ Icc (R L) (R 0) from ⟨hStart.symm ▸ hρ.1, hρ.2.le⟩)
    obtain ⟨V, hV, hEq⟩ := hm
    have hVneg : V < 0 := lt_of_le_of_ne hV.2 (fun h => hρ.2.ne (h ▸ hEq.symm))
    let v := b0vOfV n V
    have hv : v < 0 := b0vOfV_neg hVneg
    have hInv : b0Vchart n v = V := b0Vchart_b0vOfV hn hVneg
    have hvD : (a, v) ∈ b0D a := ⟨le_rfl, (b0Vchart_le_iff hn ha hv).1 (hInv.symm ▸ hV.1), hv⟩
    have hp : R (b0Vchart n v) = r (a, v) := hPaper hvD
    exact ⟨v, hvD, hEq.symm.trans (hInv ▸ hp)⟩

/-- For the frozen M4 lower chart, existence of a background partner for
every incoming label is exactly the strict upper radius margin at the seam,
given nonnegativity and monotonicity of the perturbed radius. -/
theorem mainNoncollapsing_incomingPaperPartners_iff
    {n : ℕ} (hn : 1 ≤ n) {a v V₀ Λ : ℝ} (ha : a < 0) (hav : a ≤ v) (hV₀ : 0 ≤ V₀)
    {Ωb rb φb r rε : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hSlope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rb p)
    (hPaper : EqOn (rb ∘ toUV n) r (b0D a)) (hCentre : r (a, a) = 0)
    (hStart : rε (a, a) = 0) (hMono : MonotoneOn (fun w => rε (a, w)) (Icc a v)) :
    (∀ w ∈ Icc a v, ∃ w', (a, w') ∈ b0D a ∧ rε (a, w) = r (a, w')) ↔
      rε (a, v) < rb (a, 0) := by
  have hRange := mainNoncollapsing_incomingPaperRange hn ha hV₀ hBg hSlope hPaper hCentre
  constructor
  · intro h
    exact ((hRange _).1 (h v ⟨hav, le_rfl⟩)).2
  · intro h w hw
    have hLo := hMono ⟨le_rfl, hav⟩ hw hw.1
    have hHi := hMono hw ⟨hav, le_rfl⟩ hw.2
    exact (hRange _).2 ⟨hStart ▸ hLo, hHi.trans_lt h⟩

/-- The background datum on the same fixed near-centre radius used by
the perturbed family is resolved by one inverse incoming-radius chart.
Both supplied background charts realize this datum where their radii
lie in the retained interval. -/
theorem mainNoncollapsing_backgroundDatum
    {n : ℕ} (hn : 1 ≤ n) {a V₀ Λ c : ℝ} (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ωb rb φb Ω r φ rV φV : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hSlope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rb p)
    (hPaper : IsDoubleNullSolution 3 Λ (b0D a) Ω r φ)
    (hCentre : HasCenterData (b0D a) (phiCenterLog c) Ω r φ)
    (hr : EqOn (rb ∘ toUV n) r (b0D a)) (hφ : EqOn (φb ∘ toUV n) φ (b0D a))
    (hDomain : regionI c Λ a ∪ regionII c Λ a = b0D a)
    (hrV : EqOn rb rV (regionIIV n c Λ a ∪ regionExt a V₀))
    (hφV : EqOn φb φV (regionIIV n c Λ a ∪ regionExt a V₀)) :
    let ρ₀ := |a| / 16
    ∃ φd0 : ℝ → ℝ, ρ₀ ≤ rV (a, V₀) ∧ ContDiffOn ℝ 3 φd0 (Icc 0 ρ₀) ∧
      (∀ v, (a, v) ∈ regionI c Λ a ∪ regionII c Λ a →
        r (a, v) ≤ ρ₀ → φ (a, v) = φd0 (r (a, v))) ∧
      (∀ V, (a, V) ∈ regionIIV n c Λ a ∪ regionExt a V₀ →
        rV (a, V) ≤ ρ₀ → φV (a, V) = φd0 (rV (a, V))) := by
  intro ρ₀
  let L := b0VGamma n a
  let I := Icc L V₀
  let R := fun V => rb (a, V)
  let G := fun V => φb (a, V)
  let f := G ∘ Function.invFunOn R I
  have hL : L < V₀ := (b0Vchart_neg ha).trans hV₀
  have hMap : MapsTo (fun V => (a, V)) I (b0P n a V₀) :=
    fun _ hV => ⟨le_rfl, ha, hV.1, hV.2⟩
  have hR : ContDiffOn ℝ 4 R I := hBg.2.2.2.1.comp (by fun_prop) hMap
  have hG : ContDiffOn ℝ 3 G I := hBg.2.2.2.2.1.comp (by fun_prop) hMap
  have hIso := (BnChainA.bnc01_compact_diffeomorphism hL hR (fun V hV => by
    have hd := Bnc181.hasDerivWithinAt_slice_v
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hMap hV)) hMap
    rw [hd.derivWithin (uniqueDiffOn_Icc hL V hV)]
    exact hSlope _ (hMap hV))).1
  have hAtCentre (u : ℝ) (hu : u ∈ Ico a 0) : (u, u) ∈ b0D a :=
    ⟨hu.1, le_rfl, hu.2⟩
  have hStart : R L = 0 := (hr (hAtCentre a ⟨le_rfl, ha⟩)).trans
    ((hCentre.1 _ (hAtCentre a ⟨le_rfl, ha⟩)).2.mpr rfl)
  have hMono := B0.b0Mono hΛ (hPaper.2.2.2.1.of_le (by norm_num))
    hPaper.2.2.2.2.2.1 (fun p hp => (hPaper.2.2.2.2.2.2 p hp).2.1)
    (fun u hu => (hCentre.1 _ (hAtCentre u hu)).2.mpr rfl)
    (fun u hu => (hCentre.2 _ (hAtCentre u hu) rfl).1)
  have hNeg : a / 2 < 0 := by linarith
  have hMid : (a, a / 2) ∈ b0D a := ⟨le_rfl, by linarith, hNeg⟩
  have hLabel (v : ℝ) (hv : (a, v) ∈ b0D a) : b0Vchart n v ∈ I :=
    ⟨(b0Vchart_le_iff hn ha hv.2.2).2 hv.2.1, (b0Vchart_neg hv.2.2).le.trans hV₀.le⟩
  have hMidR : |a| / 4 ≤ R (b0Vchart n (a / 2)) := by
    have h := (hMono _ hMid).2.2
    change (a / 2 - a) / 2 ≤ r (a, a / 2) at h
    rw [show R (b0Vchart n (a / 2)) = r (a, a / 2) from hr hMid, abs_of_neg ha]
    linarith only [h]
  have hMidV := hLabel _ hMid
  have hEnd : ρ₀ ≤ R V₀ := by
    have h := hIso.strictMonoOn.monotoneOn hMidV ⟨hL.le, le_rfl⟩ hMidV.2
    dsimp [ρ₀]
    linarith only [hMidR, h, abs_nonneg a]
  have hSmooth : ContDiffOn ℝ 3 f (Icc (R L) (R V₀)) :=
    hG.comp (hIso.contDiffOn_inv.of_le (by norm_num)) hIso.mapsTo_inv
  have hEndExt : (a, V₀) ∈ regionIIV n c Λ a ∪ regionExt a V₀ :=
    Or.inr ⟨le_rfl, ha, hV₀.le, le_rfl⟩
  refine ⟨f, (hrV hEndExt) ▸ hEnd, hSmooth.mono (Icc_subset_Icc hStart.le hEnd), ?_, ?_⟩
  · intro v hv _
    have hv' : (a, v) ∈ b0D a := hDomain ▸ hv
    have hR' : R (b0Vchart n v) = r (a, v) := hr hv'
    have hG' : G (b0Vchart n v) = φ (a, v) := hφ hv'
    exact hG'.symm.trans ((congrArg G (hIso.leftInvOn (hLabel v hv'))).symm.trans
      (congrArg f hR'))
  · intro V hV _
    have hVI : V ∈ I := by
      rcases hV with hII | hExt
      · obtain ⟨q, hq, hEq⟩ := hII
        have hq' : q ∈ b0D a := hDomain ▸ Or.inr hq
        have he : q.1 = a := congrArg Prod.fst hEq
        have hv : b0Vchart n q.2 = V := congrArg Prod.snd hEq
        have he' : q = (a, q.2) := Prod.ext he rfl
        exact hv ▸ hLabel q.2 (he' ▸ hq')
      · exact ⟨(b0Vchart_neg ha).le.trans hExt.2.2.1, hExt.2.2.2⟩
    exact (hφV hV).symm.trans ((congrArg G (hIso.leftInvOn hVI)).symm.trans
      (congrArg f (hrV hV)))

end CriticalCollapse.Cond
