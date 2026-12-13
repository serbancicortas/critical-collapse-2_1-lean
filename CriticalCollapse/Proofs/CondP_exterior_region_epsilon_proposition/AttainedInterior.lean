module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.Riabc272.CentreData
public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing
public import CriticalCollapse.Proofs.Prio4.FirstStripCoveredDomains
public import CriticalCollapse.Proofs.B0x287.Radius

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Geom LocRi191

/-- The inverse-chart overlap transfers every terminal label through
the first-strip edge, including the axis and seam. -/
theorem exteriorFirstDomain_terminalChart {n : ℕ} (hn : 4 ≤ n)
    {b s V₀ M : ℝ} (hbs : b < s) (hs : s < 0) (hV₀ : 0 < V₀)
    (hM : coordV n s ≤ M) {K : ℝ → ℝ}
    (hK : EqOn K (GammaCe.inverseOutgoingChart n) (Icc (B0.b0VGamma n b) M)) :
    ∀ v ∈ Icc b s, coordV n v ∈ Icc (B0.b0VGamma n b) V₀ ∧ K (coordV n v) = v := by
  intro v hv
  have hb := hbs.trans hs
  have hv0 := hv.2.trans_lt hs
  have hn' : 1 ≤ n := by omega
  have hvL : B0.b0VGamma n b ≤ coordV n v :=
    (B0.b0Vchart_le_iff hn' hb hv0).mpr hv.1
  have hvM : coordV n v ≤ M := ((B0.b0Vchart_le_iff hn' hv0 hs).mpr hv.2).trans hM
  refine ⟨⟨hvL,(B0.b0Vchart_neg hv0).le.trans hV₀.le⟩,?_⟩
  rw [hK ⟨hvL,hvM⟩,GammaCe.inverseOutgoingChart_eq_b0vOfV]
  exact B0x287.b0vOfV_b0Vchart hn hv0

/-- The two frozen negative pieces fill a single clipped mixed domain
when the curve lies between the axis and its terminal value. -/
theorem exteriorFirstDomain_eq {a c Λ ε : ℝ}
    (hCurve : ∀ u ∈ Icc a (uEpsVal ε), u ≤ vCurve ((1-ε)*c) Λ u ∧
      vCurve ((1-ε)*c) Λ u ≤ vCurve ((1-ε)*c) Λ (uEpsVal ε)) :
    regionIEpsSet c Λ a ε ∪ regionIIEpsS1Set c Λ a ε =
      kM a (uEpsVal ε) (vCurve ((1-ε)*c) Λ (uEpsVal ε)) := by
  ext p
  constructor
  · rintro (hp | hp)
    · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hCurve p.1 ⟨hp.1,hp.2.1⟩).2⟩
    · exact ⟨hp.1,hp.2.1,(hCurve p.1 ⟨hp.1,hp.2.1⟩).1.trans hp.2.2.1,hp.2.2.2⟩
  · intro hp
    rcases le_total p.2 (vCurve ((1-ε)*c) Λ p.1) with h | h
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · exact Or.inr ⟨hp.1,hp.2.1,h,hp.2.2.2⟩

/-- Restrict an attained mixed development to the paper-chart negative
domain. The outgoing slope remains positive up to the initial ray. -/
theorem exteriorFirstDomain_of_attained {Λ a b s X c ε : ℝ}
    (hΛ : Λ < 0) (hab : a < b) (hb : b < 0) (hbs : b < s) (hsX : s ≤ X)
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X)
      centerLine (phiCenterLog ((1-ε)*c)) Ωd rd φd)
    (hDomain : d.domain = kM a b X)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hBgSeg : ∀ v ∈ Icc b s, (b,v) ∈ D)
    (hBgSlope : ∀ v ∈ Icc b s, 0 < partialV D r (b,v))
    (hTrace : ∀ v ∈ Icc b s, d.radius (b,v) = r (b,v) ∧
      d.scalar (b,v) = (1-ε)*φ (b,v)) :
    let Q := kM a b s
    IsDoubleNullSolution 3 Λ Q d.lapse d.radius d.scalar ∧
    HasCenterData Q (phiCenterLog ((1-ε)*c)) d.lapse d.radius d.scalar ∧
    (∀ v, (b,v) ∈ Q → d.radius (b,v) = r (b,v) ∧ d.scalar (b,v) = (1-ε)*φ (b,v)) ∧
    (∀ p ∈ Q, 0 < partialV Q d.radius p) := by
  intro Q
  have hQ := gtContU_uniqueDiff_kM hab hbs
  have hSub : Q ⊆ d.domain := by
    rw [hDomain]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hsX⟩
  have hSol := Model2.isDoubleNullSolution_mono d.solution hSub hQ
  have hCentre : HasCenterData d.domain (phiCenterLog ((1-ε)*c))
      d.lapse d.radius d.scalar := by
    apply Riabc272.riaBc_hasCenterData d hab hb (sub_pos.mpr (hbs.trans_le hsX))
    intro u hu z hz
    rw [hDomain]
    exact ⟨hu.1,hu.2,by linarith only [hz.1],by linarith only [hu.2,hz.2]⟩
  refine ⟨hSol, hasCenterData_restrict (gtContU_solution_two d.solution) hCentre hSub hQ,
    fun v hv => hTrace v ⟨hv.2.2.1,hv.2.2.2⟩, ?_⟩
  have hSeg : ∀ v ∈ Icc b s, (b,v) ∈ Q :=
    fun v hv => ⟨hab.le,le_rfl,hv.1,hv.2⟩
  have hTerm (v : ℝ) (hv : v ∈ Icc b s) : 0 < partialV Q d.radius (b,v) := by
    have h1 := GammaCe.trace_hasDerivWithinAt hSeg
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hSeg v hv))
    have h2 := GammaCe.trace_hasDerivWithinAt hBgSeg
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hBgSeg v hv))
    have he := (uniqueDiffOn_Icc hbs v hv).eq_deriv _ h1
      (h2.congr (fun z hz => (hTrace z hz).1) (hTrace v hv).1)
    exact he ▸ hBgSlope v hv
  intro p hp
  let e := min p.2 b
  have he : p.1 ≤ e := le_min hp.2.2.1 hp.2.1
  have hLine (t : ℝ) (ht : t ∈ Icc p.1 e) : (t,p.2) ∈ Q :=
    ⟨hp.1.trans ht.1,ht.2.trans (min_le_right _ _),ht.2.trans (min_le_left _ _),hp.2.2.2⟩
  have hEnd : (e,p.2) ∈ Q := hLine e ⟨he,le_rfl⟩
  have hPos : 0 < partialV Q d.radius (e,p.2) := by
    rcases le_total p.2 b with h | h
    · have hEq : e = p.2 := min_eq_left h
      have hC := (hasCenterData_restrict (gtContU_solution_two d.solution) hCentre hSub hQ)
      rw [(hC.2 _ hEnd hEq).1]
      norm_num
    · rw [show e = b from min_eq_right h]
      exact hTerm p.2 ⟨h,hp.2.2.2⟩
  exact hPos.trans_le (RrChainB.rrF1D_outgoingTransport hSol hΛ.le he hLine
    (fun t ht => (hCentre.1 _ (hSub (hLine t ht))).1))

/-- The same attained fields give the first strip in the perturbed power
coordinate with the frozen lapse factor. -/
theorem exteriorFirstStrip_power {Λ a X c ε : ℝ} (hΛ : Λ < 0)
    (hε : 0 < ε) (hc : (1-ε)*c ≠ 0) (hc1 : ((1-ε)*c)^2 < 1)
    (hab : a < uEpsVal ε) (hTop : vCurve ((1-ε)*c) Λ (uEpsVal ε) ≤ X)
    (hFloor : ∀ u ∈ Icc a (uEpsVal ε), u ≤ vCurve ((1-ε)*c) Λ u)
    {Ωd rd φd : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a (uEpsVal ε) X) (dataM a (uEpsVal ε) X)
      centerLine f Ωd rd φd) (hDomain : d.domain = kM a (uEpsVal ε) X) :
    let S := regionIIEpsS1Set c Λ a ε
    let G := coordVEpsMap c ε
    let S' := (fun p : ℝ × ℝ => (p.1,G p.2)) '' S
    let nε := 1 / (2 * (1 - ((1-ε)*c)^2))
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ S' Ω r φ ∧
      ∀ p ∈ S, r (p.1,G p.2) = d.radius p ∧ φ (p.1,G p.2) = d.scalar p ∧
        Ω (p.1,G p.2) = 2 * nε * |G p.2| ^ (2 * nε - 1) * d.lapse p := by
  intro S G S' nε
  let b := uEpsVal ε
  let s := vCurve ((1-ε)*c) Λ b
  let q := 1 - ((1-ε)*c)^2
  have hq : 0 < q := sub_pos.mpr hc1
  have hb : b < 0 := Elem.uEps_neg hε
  have hs : s < 0 := Riixi300.xi_vCurve_neg_of_neg hc hΛ hb
  have hEq : RrChainC.firstStrip c Λ a ε = S := by
    ext p
    unfold RrChainC.firstStrip NCData.regionIIEps Rrx294.epsilonSeam
    rw [Eps290.vCurveEps_eq_vCurve]
    change ((a ≤ p.1 ∧ p.1 ≤ b ∧ vCurve ((1-ε)*c) Λ p.1 ≤ p.2 ∧ p.2 ≤ 0) ∧ p.2 ≤ s)
      ↔ (a ≤ p.1 ∧ p.1 ≤ b ∧ vCurve ((1-ε)*c) Λ p.1 ≤ p.2 ∧ p.2 ≤ s)
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hs.le⟩,h.2.2.2⟩⟩
  have hS : S ⊆ kM a b X := by
    intro p hp
    exact ⟨hp.1,hp.2.1,(hFloor _ ⟨hp.1,hp.2.1⟩).trans hp.2.2.1,hp.2.2.2.trans hTop⟩
  have hSD : S ⊆ d.domain := hDomain.symm ▸ hS
  have hDiff := (Prio4.firstStrip_coveredUniqueDiff d hΛ hε hc hc1 hab (hEq.symm ▸ hS)).1
  rw [hEq,inter_eq_left.mpr hSD] at hDiff
  have hSol := Model2.isDoubleNullSolution_mono d.solution hSD hDiff
  have hNeg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 := hp.2.2.2.trans_lt hs
  have hnε : 2 * nε = q⁻¹ := by
    change 2 * (1 / (2*q)) = q⁻¹
    field_simp
  have hInv : 1 / (2 * nε) = q := by rw [hnε,one_div,inv_inv]
  have hG (v : ℝ) (hv : v < 0) : G v = EpsChainB.negativePowerChart q v := by
    change -|v| ^ (1 / (2 * nε)) = _
    rw [hInv,abs_of_neg hv]
    rfl
  let w := fun p : ℝ × ℝ => (p.1,EpsChainB.negativePowerChart q⁻¹ p.2)
  let Ω := fun p => d.lapse (w p) / (q * (-(w p).2)^(q-1))
  have hImage : (fun p : ℝ × ℝ => (p.1,EpsChainB.negativePowerChart q p.2)) '' S = S' := by
    apply Set.image_congr
    intro p hp
    exact Prod.ext rfl (hG p.2 (hNeg p hp)).symm
  refine ⟨Ω,d.radius ∘ w,d.scalar ∘ w,?_,?_⟩
  · rw [← hImage]
    exact (EpsChainB.negativePowerChart_solution_iff hq hNeg 3).mpr hSol
  · intro p hp
    have hv := hNeg p hp
    have hw : w (p.1,G p.2) = p := by
      dsimp only [w]
      rw [hG p.2 hv, EpsChainB.negativePowerChart_inverse hq.ne' hv]
    refine ⟨congrArg d.radius hw,congrArg d.scalar hw,?_⟩
    change d.lapse (w (p.1,G p.2)) / (q * (-(w (p.1,G p.2)).2)^(q-1)) = _
    rw [hw,hnε,hG p.2 hv,EpsChainB.negativePowerChart,abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hv.le) _),
      ← Real.rpow_mul (neg_nonneg.mpr hv.le)]
    have he : q * (q⁻¹ - 1) = -(q - 1) := by field_simp; ring
    rw [he,Real.rpow_neg (neg_nonneg.mpr hv.le),div_eq_mul_inv,mul_inv]
    ring

end CriticalCollapse.Cond
