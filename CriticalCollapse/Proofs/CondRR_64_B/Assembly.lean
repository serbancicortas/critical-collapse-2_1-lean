module

public import CriticalCollapse.Proofs.Skel.RR_64_B
public import CriticalCollapse.Proofs.CondRR_64_B.ClosedRows
public import CriticalCollapse.Proofs.CondRR_64_B.Geometry
public import CriticalCollapse.Proofs.CondRR_64_B.SeamRows
public import CriticalCollapse.Proofs.CondRR_64_B.SeamTransfer

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC
  RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211 RrChainA RrChainB GarfEight
open scoped Topology

set_option autoImplicit false

private theorem admissibleEta {n : ℕ} (hn : 4 ≤ n) :
    (6 * (n : ℝ) - 1) / (320 * (n : ℝ)^2) ∈ Ioc (0 : ℝ)
      ((6 * (n : ℝ) - 1) / (160 * (n : ℝ)^2)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := by linarith
  have hnum : 0 < 6 * (n : ℝ) - 1 := by linarith
  refine ⟨div_pos hnum (by positivity), div_le_div_of_nonneg_left hnum.le (by positivity) ?_⟩
  nlinarith [sq_nonneg (n : ℝ)]

private theorem correctedChart_injOn {H : ℝ → ℝ} {z V : ℝ} {T : Set (ℝ × ℝ)}
    (hH : ContDiffOn ℝ 1 H (Icc z V)) (hMap : MapsTo Prod.snd T (Icc z V)) :
    InjOn (fun p => (p.1, renormalizedV H V p.2)) T := by
  intro p hp q hq hpq
  have hpJ := hMap hp
  have hqJ := hMap hq
  obtain ⟨hFst, hSnd⟩ := Prod.mk.inj hpq
  refine Prod.ext hFst ?_
  by_cases hWide : z < V
  · exact (rrF1ChDef_diffeomorphism hWide 1 hH).strictMonoOn.injOn hpJ hqJ hSnd
  · exact (le_antisymm hpJ.2 ((le_of_not_gt hWide).trans hpJ.1)).trans
      (le_antisymm hqJ.2 ((le_of_not_gt hWide).trans hqJ.1)).symm

private theorem exp_neg_cube (x : ℝ) : (Real.exp (-x))^3 = Real.exp (-3*x) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Assemble RR-64-B on the prescribed first-strip development from the
audited estimates and seam identities. -/
theorem RR_64_B_of_skel
    (h_RR_64_B2 : Skel.RR_64_B2) (h_RR_64_B2_SEAM : Skel.RR_64_B2_SEAM) :
    Skel.RR_64_B := by
  intro n hn Λ hΛ hB1 U1 e1 hSIDES eta hSIDESeta US eS U2 e2
  have hEta : eta ∈ Ioc (0 : ℝ) ((6 * (n : ℝ) - 1) / (160 * (n : ℝ)^2)) :=
    admissibleEta hn
  obtain ⟨C₂₃, hC₂₃, hB2⟩ := h_RR_64_B2 n Λ hn hΛ
  have hBoundsOnCommonRange := hB2 eta hEta
  obtain ⟨_, _, hSeam⟩ := h_RR_64_B2_SEAM n Λ hn hΛ
  obtain ⟨UG, hUG, eG, heG, hUnion⟩ := rr64b_solutionOnMixedUnion hn hΛ
  obtain ⟨heB, heB₁₆, Cγ, hCγ, Cd, hCd, Cr, hCr, Cu, hCu, lo, hlo, hi, hhi,
    C, hC, B, hB, J₀, hJ₀, hConstruct⟩ := hB1.choose_spec.2.choose_spec
  let E := 1 / (200 * (n : ℝ)^2)
  let e := min eG E
  have hE : 0 < E := by
    dsimp only [E]
    have : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  refine ⟨1, by norm_num, ?_⟩
  intro η hη
  refine ⟨UG, hUG, e, lt_min heG hE, min_le_right _ _,
    C₂₃, hC₂₃, Cγ, hCγ, Cd, hCd, Cr, hCr, Cu, hCu,
    lo, hlo, hi, hhi, C, hC, B, hB, J₀, hJ₀, ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps hε
  have restrictU {u : ℝ} (h : min UG U2 ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1, hu.2⟩
  have restrictE {E' : ℝ} (h : min e e2 ≤ E') : eps ∈ Ioo (0 : ℝ) (min E' (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ h)⟩
  have hu2 := restrictU (min_le_right UG U2)
  have hε2 := restrictE (min_le_right e e2)
  have huB := restrictU ((min_le_right UG U2).trans (min_le_left U1 US))
  have he21 : e2 ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεB := restrictE ((min_le_right e e2).trans he21)
  have hε₁₆ : eps ≤ 1/16 := (hεB.2.le.trans (min_le_left _ _)).trans heB₁₆
  intro c t d a b m β K S I X
  obtain ⟨hc₀, hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans
    (rrP_parameterShifts hc₀ hc₁ hε.1.le hε₁₆).2.2.2.1)
  have hPower := rr64b_powerChart (uIn := uIn) hΛ hε.1 hd
  refine ⟨hPower.1, hPower.2, ?_⟩
  intro P₀ a₀
  obtain ⟨ηMixed, XL, Ωm, rm, φm, hMixed, dev, hMax, hID, hISub, hCenter, hData,
    hPSub, hSSub, hSolS, hSolT, hRaw, hRadius, hMetric, hPoint,
    source, z, hz, hDom, hDomEps, hΩEq, hrEq, hφEq, hH, hMap, hThat, hχ, hSmall, hFirst⟩ :=
    hConstruct uIn huB V₀ hV₀ Ωb rb φb hBg hBgC eps hεB
  have hSol := hUnion uIn (restrictU (min_le_left _ _))
    eps (restrictE ((min_le_left _ _).trans (min_le_left _ _))) source.hab hPSub dev.solution
  refine ⟨ηMixed, XL, Ωm, rm, φm, hMixed, dev, hMax, hID, hISub, hCenter, hData,
    hPSub, hSSub, hSol, hSolS, hSolT, hRaw, hRadius, hMetric, hPoint,
    source, z, hz, hDom, hDomEps, hΩEq, hrEq, hφEq, hH, hMap, hThat, hχ, hSmall, hFirst, ?_⟩
  intro seam left right leftOpen rightOpen logHat logPower scalar g j Q radius₂ scalar₂
    scalarMixed lapseMixed₁ radiusMixed₁ radiusMixed₂ lapseMixed₂ c23 closedRows openRows
  have hBounds := hBoundsOnCommonRange uIn hu2 V₀ hV₀ Ωb rb φb hBg hBgC eps hε2
    dev.lapse dev.radius dev.scalar hSol hCenter hData source z hz hDom hDomEps hΩEq hrEq hφEq hH hMap
  have hContinuity := hSeam uIn huB V₀ hV₀ Ωb rb φb hBg hBgC eps hεB
    dev.lapse dev.radius dev.scalar hSol hCenter hData source z hz hDom hDomEps hΩEq hrEq hφEq hH hMap
  have hJumps := rr64b_seamRows_of_seam h_RR_64_B2_SEAM n Λ hn hΛ
    uIn huB V₀ hV₀ Ωb rb φb hBg hBgC eps hεB dev.lapse dev.radius dev.scalar hSol hCenter hData
    source z hz hDom hDomEps hΩEq hrEq hφEq hH hMap
  -- The target and the audited rows use the same chart maps.
  let P := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
  let T := P '' S
  let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
  let H₀ := fun v => eps * (2-eps) * Real.log (2 * partialV source.domain source.radius (t,v))
  let H := fun W => if seam < W then H₀ (outgoingPowerInverse m W) else H₀ (outgoingPowerInverse m seam)
  let χ := renormalizedV H Vend
  let Fhat := fun p : ℝ × ℝ => (p.1, χ p.2)
  have hSide := rr64b_closedRows_of_closures (uIn := uIn) (d := d) (m := m)
    (z := z) (σ := seam) (Vend := Vend) (P := P) (F := Fhat) (H := H)
    (uC := fun W => -(|W|/K)^(1/β)) (L := fun q => logPower q - H q.2)
    hΛ hε.1 hd source.hab hC₂₃.le hBounds.2.1
  have hInject : InjOn Fhat T := correctedChart_injOn hH hMap
  have hPullback {D : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ T)
      (h : Fhat q ∈ (Fhat ∘ P) '' (S ∩ D)) : q ∈ P '' (S ∩ D) := by
    obtain ⟨p, hp, heq⟩ := h
    exact ⟨p, hp, hInject (mem_image_of_mem _ hp.1) hq heq⟩
  have hLeftEq : left = Fhat '' (P '' (S ∩ Prod.snd ⁻¹' Iic t)) := (image_image Fhat P _).symm
  have hRightEq : right = Fhat '' (P '' (S ∩ Prod.snd ⁻¹' Ici t)) := (image_image Fhat P _).symm
  have hLeftOpenEq : leftOpen = Fhat '' (P '' (S ∩ Prod.snd ⁻¹' Iio t)) :=
    (image_image Fhat P _).symm
  have hRightOpenEq : rightOpen = Fhat '' (P '' (S ∩ Prod.snd ⁻¹' Ioi t)) :=
    (image_image Fhat P _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hBounds.1 q hq
    · intro hqLeft
      obtain ⟨h₁, h₂, h₃, _⟩ := hSide false q (hPullback hq hqLeft)
      simp only [hLeftEq]
      exact ⟨h₁, h₂, h₃⟩
    · intro hqRight
      obtain ⟨h₁, h₂, h₃, _⟩ := hSide true q (hPullback hq hqRight)
      simp only [hRightEq]
      exact ⟨h₁, h₂, h₃⟩
    · intro hqLeft
      obtain ⟨_, _, _, _, _, _, _, h₁, h₂, _⟩ := hBounds.2.2.1 false q (hPullback hq hqLeft)
      simp only [hLeftOpenEq]
      exact ⟨h₁, h₂⟩
    · intro hqRight
      obtain ⟨_, _, _, _, _, _, _, h₁, h₂, _⟩ := hBounds.2.2.1 true q (hPullback hq hqRight)
      simp only [hRightOpenEq]
      exact ⟨h₁, h₂⟩
  · intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hContinuity.1, hContinuity.2.1, hContinuity.2.2.1, hContinuity.2.2.2.1,
      hContinuity.2.2.2.2.1, hContinuity.2.2.2.2.2.1, hContinuity.2.2.2.2.2.2.1]
  · intro side hside q hq hqSide u v p
    simp only [mem_insert_iff, mem_singleton_iff] at hside
    rcases hside with rfl | rfl
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, _⟩ := hBounds.2.2.1 false q (hPullback hq hqSide)
      simp only [u, v, p, hLeftOpenEq]
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, _⟩ := hBounds.2.2.1 true q (hPullback hq hqSide)
      simp only [u, v, p, hRightOpenEq]
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · intro q hq s neg model
    have hg : (g q)^3 = Real.exp (-3 * H q.2) := exp_neg_cube _
    simpa only [hg] using hBounds.2.2.2 q hq
  · intro isRight
    cases isRight
    · simp only [Bool.false_eq_true, ite_false]
      intro q hq
      exact (hSide false q hq).2.2.2
    · simp only
      intro q hq
      exact (hSide true q hq).2.2.2
  · intro isRight
    cases isRight
    · simp only [Bool.false_eq_true, ite_false]
      intro q hq
      exact (hBounds.2.2.1 false q hq).2.2.2.2.2.2.2.2.2
    · simp only
      intro q hq
      exact (hBounds.2.2.1 true q hq).2.2.2.2.2.2.2.2.2
  · intro h₂ δ
    refine ⟨hJumps.1, ?_⟩
    intro q hq hqSeam p gSeam vl vr traces
    obtain ⟨hTrace, hJump⟩ := hJumps.2 q hq hqSeam
    have hLapseJump := rr64b_lapseJump_of_seam h_RR_64_B2_SEAM n Λ hn hΛ
      uIn huB V₀ hV₀ Ωb rb φb hBg hBgC eps hεB dev.lapse dev.radius dev.scalar
      hSol hCenter hData source z hz hDom hDomEps hΩEq hrEq hφEq hH hMap q hq hqSeam
    have hG : gSeam = g q := congrArg (fun W => Real.exp (-H W)) hqSeam.symm
    simp only [hG]
    refine ⟨hTrace.1, hTrace.2.1, hTrace.2.2.1, hTrace.2.2.2, hLapseJump, ?_⟩
    intro hStrict
    have hSigned := hJump.mpr (Or.inl hStrict.ne)
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hSigned.2

end CriticalCollapse.Cond
