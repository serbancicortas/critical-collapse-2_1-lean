module

public import CriticalCollapse.Proofs.RrChainD.FirstStripPrescribedCorrectedLapse
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedFieldRows
public import CriticalCollapse.Proofs.RrChainD.FirstStripPowerGamma
public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteSweepScalar
public import CriticalCollapse.Proofs.RrChainD.FirstStripRealCorrectedEnergy
public import CriticalCollapse.Proofs.MiscBGB.SourceSeam
public import CriticalCollapse.Proofs.EpsChainB.FirstStripCoveredScalar

public import CriticalCollapse.Proofs.RrChainC.StripSeamBounds
public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData Elem LocRi191 Gcc258 RrChainA RrChainB B0 MiscBGB Ri211 DoubleNull
  GammaCe GarfExact Rij276 EpsChainB RrChainC MeasureTheory Riixi300

/-- RR-64-B §3.5. The prescribed mixed development satisfies the
first-strip pointwise radius, Gamma, scalar and lapse estimates on the
actual normalized image. The chart and signed anomaly come from its
prescribed cone. All numerical coefficients precede cone and epsilon. -/
theorem rr64b1_prescribedCorrectedPointwise {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ E > 0, ∃ lo > 0, ∃ hi > 0, ∃ gl > 0, ∃ gh > 0, ∃ C_N > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0:ℝ) (min E (eps1 uIn)),
      let t := uEps eps
      let vCap := vCurveEps c Λ eps t
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      let a := phiCenterLog d
      uIn < t → t < vCap →
      ∀ X η : ℝ, ∀ (XL : ℝ → ℝ × ℝ × ℝ) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a XL Ω₀ r₀ φ₀ →
      ∀ M : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment M → I ⊆ M.domain →
      (∀ v ∈ Icc t vCap, M.radius (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
        M.scalar (t,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,v))) →
      let S := firstStrip c Λ uIn eps
      let α := d^2
      let b := 1-α
      let m := 1/(2*b)
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let P := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let ρ := M.radius ∘ w
      let Φ := M.scalar ∘ w
      let O := fun q => M.lapse (w q)/(b*(-(w q).2)^(b-1))

      0 < c →
      kM uIn t vCap ⊆ M.domain ∧ IsDoubleNullSolution 3 Λ S M.lapse M.radius M.scalar ∧
      (∀ p ∈ S,
        |Model2.renormLapse M.domain M.lapse M.radius p/gammaA d Λ p-1| ≤ C*|p.1|^(2-alphaC d) ∧
        ∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC d) ∧
          partialV M.domain M.radius p = dvRA d Λ p*(1+e)) ∧
      (∀ gEnd : ℝ → ℝ,
        gEnd (Rrx294.epsilonVSeam n c Λ eps) =
          Model2.renormLapse M.domain M.lapse M.radius (t,vCap) →
        ∀ u ∈ Icc uIn t,
          let p := (u,vCap)
          |partialU M.domain M.scalar p| ≤ C_N*|u|^(-1:ℝ) ∧
          |M.radius p-|u|/2| ≤ C_N*|u|^(c^2+2) ∧
          |partialU M.domain M.radius p+1/2| ≤ C_N*|u|^2 ∧
          |Real.log (Model2.renormLapse M.domain M.lapse M.radius p /
            Rrx294.stripGammaA Λ α t gEnd (u,Rrx294.epsilonVSeam n c Λ eps))| ≤
              C_N*|u|^(2-c^2*(c^2+1))) ∧
      ∃ D : NonCollapsingSolutionData t vCap eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        let V := firstStripPowerV c eps
        let v := outgoingPowerInverse (firstStripIndex c eps)
        let H := fun x => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (t,x))
        let E := fun W => if V t < W then H (v W) else H (v (V t))
        let g := renormalizedV E (V vCap)
        ∃ left < V t,
          let J := Icc left (V vCap)
          let gi := Function.invFunOn g J
          let F' := fun q : ℝ × ℝ => (q.1,g q.2)
          let P' := F' '' P
          let w' := fun q : ℝ × ℝ => (q.1,gi q.2)
          let O' := fun q => O (w' q)*Real.exp (-E (gi q.2))
          let ρ' := ρ ∘ w'
          let Φ' := Φ ∘ w'
          let β := 2-alphaC d
          let k := (curveCoeffEps c Λ eps)^b
          let VC := fun u : ℝ => -(k*|u|^β)
          let uC := fun W : ℝ => -(|W|/k)^(1/β)
          let θ := fun x => Real.sqrt (M.radius (uCurve d Λ x,x))*
            partialV M.domain M.scalar (uCurve d Λ x,x)/partialV M.domain M.radius (uCurve d Λ x,x)
          let φC := fun u => M.scalar (u,vCurve d Λ u)
          let ψ := fun q => M.scalar (w q)-phiA d Λ θ φC (w q)
          let K := (2:ℝ)^(2*(n:ℝ))
          ContDiffOn ℝ 1 E J ∧ MapsTo Prod.snd P J ∧ g (V vCap) = V vCap ∧
          UniqueDiffOn ℝ P' ∧
          (∀ q ∈ P,
            let Q := {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
            (∫ W in g (VC q.1)..g q.2, (partialV P' (ψ ∘ w') (q.1,W))^2) +
              (∫ z in F' '' Q, |z.1|⁻¹*(partialV P' (ψ ∘ w') z)^2 ∂(volume.prod volume)) ≤
                |q.1|^(RiiEps.energyOne m) ∧
            (∫ u in q.1..uC q.2, |u|^α*(partialU P' (ψ ∘ w') (u,g q.2))^2) ≤
                (1/2:ℝ)*|q.1|^(RiiEps.energyTwo m)) ∧
          ∀ q ∈ P,
            let U := |q.1|
            let W := U^(α+2)+|g q.2|^(2*m-1)
            let G := (U^2+|g q.2|^(2*m-1)*U^(-α))⁻¹
            let uC := uCurve d Λ (negativePowerChart b⁻¹ q.2)
            |ρ' (F' q)-U/2| ≤ C*U^(α+2) ∧
            |partialU P' ρ' (F' q)+1/2| ≤ C*U^2 ∧
            (lo/(2*K))*W ≤ partialV P' ρ' (F' q) ∧ partialV P' ρ' (F' q) ≤ (2*K*hi)*W ∧
            (lo/2)*U^α ≤ O' (F' q) ∧ O' (F' q) ≤ (2*hi)*U^α ∧
            (gl/K)*G ≤ O' (F' q)/partialV P' ρ' (F' q) ∧
            O' (F' q)/partialV P' ρ' (F' q) ≤ (K*gh)*G ∧
            |partialU P' Φ' (F' q)-d/U| ≤ C*U^(1-alphaC d) ∧
            |partialV P' Φ' (F' q)| ≤ C*(|g q.2|^(m-1)*U^(-(1/2):ℝ)+U^(α+1)) ∧
            |partialU P' (partialV P' Φ') (F' q)| ≤
              C*(|g q.2|^(m-1)*U^(-(3/2):ℝ)+U^α) ∧
            |derivWithin E J q.2| ≤ C*eps ∧
            |partialU P' (fun z => Real.log (O' z)) (F' q)| ≤ C*U^(-1:ℝ) ∧
            |partialU P' (partialU P' ρ') (F' q)| ≤ C*U ∧
            |partialV P' (fun z => Real.log (O' z)) (F' q)| ≤
              C*(U^(α+1)+|g q.2|^(m-1)*|uC|^(-(1/2):ℝ)) := by
  obtain ⟨A,hA,UD,hUD,ED,hED,HD⟩ := rr64b1_prescribedFiniteData hn hΛ
  obtain ⟨T,hT,UT,hUT,ET,hET,HT⟩ := rr64b1_prescribedCorrectedLapse hn hΛ
  have hBc := b0c_sq_eq n hn
  have hBc' : b0c n^2 = 1-1/(2*(n:ℝ)) := by
    rw [hBc]
    field_simp [show (n:ℝ) ≠ 0 by positivity]
  obtain ⟨US,hUS,ES,hES,L,hL,Cγ,hCγ,Cr,hCr,gl,hgl,gh,hgh,lo,hlo,hi,hhi,B,hB,HS⟩ :=
    rr64b1_finiteMixedSweepScalar n (b0c n) Λ A hn hBc' (b0Par_c_pos n hn) hΛ hA
  let Ecut := min ED (min ET (min ES (1/16)))
  let C := 1+L+B+T+Cγ+Cr+2*(2:ℝ)^(2*(n:ℝ))*B
  have hC₀ : 0 ≤ 2*(2:ℝ)^(2*(n:ℝ))*B := by positivity
  have hLC : L ≤ C := by dsimp [C]; linarith only [hB,hT,hCγ,hCr,hC₀]
  have hBC : B ≤ C := by dsimp [C]; linarith only [hL,hT,hCγ,hCr,hC₀]
  have hTC : T ≤ C := by dsimp [C]; linarith only [hL,hB,hCγ,hCr,hC₀]
  have hBC' : 2*(2:ℝ)^(2*(n:ℝ))*B ≤ C := by dsimp [C]; linarith only [hL,hB,hT,hCγ,hCr]
  have hCγC : Cγ ≤ C := by dsimp [C]; linarith only [hL,hB,hT,hCr,hC₀]
  have hCrC : Cr ≤ C := by dsimp [C]; linarith only [hL,hB,hT,hCγ,hC₀]
  have hC1 : 1 ≤ C := by dsimp [C]; linarith only [hL,hB,hT,hCγ,hCr,hC₀]
  obtain ⟨UN,hUN,_,CN,hCN,HN⟩ := strip2B_seamBounds hn hΛ hC1
  let U := min UD (min UT (min US UN))
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hUD (lt_min hUT (lt_min hUS hUN)),Ecut,
    lt_min hED (lt_min hET (lt_min hES (by norm_num))),lo,hlo,hi,hhi,gl,hgl,gh,hgh,CN,hCN,?_⟩
  intro c hc uIn hu eps he t vCap d I a hIn hTop X η XL Ω₀ r₀ φ₀ hMix M hMax hI hTrace
    S α b m F P w ρ Φ O hc₀
  have hcEq : c = b0c n := by
    have h := b0Par_c_pos n hn
    have hs : (c-b0c n)*(c+b0c n) = 0 := by nlinarith only [hc.trans hBc.symm]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (add_pos hc₀ h).ne')
  subst c
  have huOf {u : ℝ} (h : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have heOf {e : ℝ} (h : Ecut ≤ e) : eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  have heS : eps ∈ Ioo (0:ℝ) ES :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have he16 : eps ≤ (1:ℝ)/16 := he.2.le.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hCap : vCap ≤ X := (M.sub (hI (show (t,vCap) ∈ I from
    ⟨hIn.le,le_rfl,hTop.le,le_rfl⟩))).2.2.2
  obtain ⟨hIRad,hRows⟩ := HD (b0c n) hBc uIn (huOf (min_le_left _ _))
    eps (heOf (min_le_left _ _)) hIn hTop X η XL Ω₀ r₀ φ₀ hMix M hMax hI hTrace
  obtain ⟨hCover,hSub,hDiff,hSol,HRel,HEnergy,HRaw⟩ := HS eps heS uIn
    (huOf ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) X η hIn hCap
    a XL Ω₀ r₀ φ₀ hMix M hMax hI
    (fun u hu' => by
      obtain ⟨hz,_,hU,hV,hθ,hR,hRu,hRv,hγ⟩ := hRows u hu'
      exact ⟨(hIRad _ hz).2,hU,hV,hθ,hR,hRv,hRu,hγ⟩)
    (fun p hp => (hIRad p hp).1)
  obtain ⟨D,hDom,hCenter,left,hleft,hExt,hJP,hEnd,hP',hChart,HLapse⟩ :=
    HT (b0c n) hBc uIn (huOf ((min_le_right _ _).trans (min_le_left _ _)))
      eps (heOf ((min_le_right _ _).trans (min_le_left _ _))) hIn hTop X η XL Ω₀ r₀ φ₀
      hMix M hMax hI hTrace hc₀
  have hPhysical := Model2.isDoubleNullSolution_mono M.solution hSub hDiff
  have hht := uEps_neg he.1
  obtain ⟨hcPos,hcOne⟩ := rrP_sourceParameterBounds hn hBc
  have hShift := Rrx294.rrP_parameterShifts hcPos hcOne he.1.le he16
  have ha₁ : α < 1 := hShift.2.2.2.2.1.trans_lt hcOne
  have hb : 0 < b := sub_pos.mpr ha₁
  have hd : d ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hNeg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he.1 hd p hp
  refine ⟨hCover,hPhysical,?_,?_,D,hDom,hCenter,?_⟩
  · intro p hp
    obtain ⟨hGamma,e,he',hSlope⟩ := HRel p hp
    exact ⟨hGamma.trans (mul_le_mul_of_nonneg_right hCγC (by positivity)),
      e,he'.trans (mul_le_mul_of_nonneg_right hCrC (by positivity)),hSlope⟩
  · intro gEnd hEnd u hu p
    let γ := Model2.renormLapse M.domain M.lapse M.radius
    have hS (x : ℝ) (hx : x ∈ Icc uIn t) : (x,vCap) ∈ S :=
      strip2Z0_incomingInFirstStrip hΛ hd he.1 hx
    have hFw (x : ℝ) (hx : x ∈ Icc uIn t) : w (F (x,vCap)) = (x,vCap) :=
      Prod.ext rfl (negativePowerChart_inverse hb.ne' (hNeg _ (hS x hx)))
    have hG (x : ℝ) (hx : x ∈ Icc uIn t) : 0 < γ (x,vCap) := by
      have hh := (HRaw (F (x,vCap)) (mem_image_of_mem F (hS x hx))).2.2.2.2.2.1
      change gl*(|x|^2+|(F (x,vCap)).2|^(2*m-1)*|x|^(-α))⁻¹ ≤ γ (w (F (x,vCap))) at hh
      rw [hFw x hx] at hh
      have hx₀ : 0 < |x| := abs_pos.mpr (hx.2.trans_lt hht).ne
      exact (by positivity : 0 < gl*(|x|^2+|(F (x,vCap)).2|^(2*m-1)*|x|^(-α))⁻¹).trans_le hh
    have hRu := (negativePowerChart_partials hb hNeg hDiff (hS u hu)
      (hPhysical.2.2.2.1.differentiableOn (by norm_num) _ (hS u hu))).1
    have hPu := (negativePowerChart_partials hb hNeg hDiff (hS u hu)
      (hPhysical.2.2.2.2.1.differentiableOn (by norm_num) _ (hS u hu))).1
    have hRu' : partialU P ρ (F p) = partialU M.domain M.radius p :=
      hRu.trans (Model2.partialU_subset hSub hDiff (hS u hu)
        (M.solution.2.2.2.1.differentiableOn (by norm_num) _ (hSub (hS u hu))))
    have hPu' : partialU P Φ (F p) = partialU M.domain M.scalar p :=
      hPu.trans (Model2.partialU_subset hSub hDiff (hS u hu)
        (M.solution.2.2.2.2.1.differentiableOn (by norm_num) _ (hSub (hS u hu))))
    obtain ⟨hr,hrU,_,_,_,_,_,_,_,_,_,hφ,_,_⟩ := HRaw (F p) (mem_image_of_mem F (hS u hu))
    change |M.radius (w (F p))-|u|/2| ≤ _ at hr
    rw [show p = (u,vCap) from rfl,hFw u hu] at hr
    rw [hRu'] at hrU
    rw [hPu'] at hφ
    have hUNu : -UN ≤ u :=
      (huOf ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).1.trans hu.1
    have hMoment (x : ℝ) (hx : x ∈ Icc uIn t) :
        |γ (x,vCap)/gammaA d Λ (x,vCap)-1| ≤ C*|x|^(2-alphaEps (b0c n) eps) :=
      (HRel _ (hS x hx)).1.trans (mul_le_mul_of_nonneg_right hCγC (by positivity))
    have htI : t ∈ Icc uIn t := ⟨hIn.le,le_rfl⟩
    rw [hBc]
    exact HN (gEnd := gEnd) hBc he.1 he16 hUNu hu.2 (hG u hu) (by rw [hEnd]; exact hG t htI)
      (hr.trans (mul_le_mul_of_nonneg_right hLC (by positivity)))
      (hrU.trans (mul_le_mul_of_nonneg_right hLC (by positivity)))
      (hφ.trans (mul_le_mul_of_nonneg_right hBC (by positivity))) (hMoment u hu)
      (by rw [hEnd]; exact hMoment t htI)
  · intro V v H E g
    refine ⟨left,hleft,?_⟩
    intro J gi F' P' w' O' ρ' Φ' β k VC uC0 θ φC ψ K
    have hNegU (q : ℝ × ℝ) (hq : q ∈ P) : q.1 < 0 := by
      obtain ⟨p,hp,rfl⟩ := hq
      exact hp.1.2.1.trans_lt hht
    obtain ⟨_,hmn,_⟩ := rr64bW_indexBounds hn hBc he.1.le he16
    change m ≤ (n:ℝ) at hmn
    have hm : 1 ≤ m := by
      have hbd : 2*b ≤ 1 := by
        have hα : (3/4:ℝ) < α := hShift.2.2.2.1
        dsimp only [b]
        linarith only [hα]
      exact (le_div_iff₀ (by positivity : 0 < 2*b)).2 (by simpa only [one_mul] using hbd)
    have hRight : V t < V vCap := by
      unfold V firstStripPowerV
      apply neg_lt_neg
      exact Real.rpow_lt_rpow (abs_nonneg vCap)
        (by rw [abs_of_neg (vCurveEps_neg (b0c n) Λ eps _ hΛ hd hht),abs_of_neg hht]
            exact neg_lt_neg hTop) (by positivity : 0 < 1/(2*m))
    have hGamma := rr64b1_powerGamma (Ω := M.lapse) hb hNeg hSub hDiff
      (M.solution.2.2.2.1.differentiableOn (by norm_num))
    have HFields := rr64b1_correctedFieldRows (d := d) (δ := 1-alphaC d)
      (a := left) (b := V vCap) (α := α) (L := L) (n := (n:ℝ)) (m := m)
      (O := O) (R := ρ) (Φ := Φ) (B := B) (lo := lo) (hi := hi) (gl := gl) (gh := gh)
      (hleft.trans hRight) hExt hSol.2.1 hJP
      (hSol.2.2.1.of_le (by norm_num)) hSol.2.2.2.2.2.1
      (hSol.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.2.1.of_le (by norm_num))
      hm hmn hB.le hlo hhi hgl hgh hNegU hChart
      (fun q hq => by
        obtain ⟨hr,hu,_,_,_,hGl,hGh,hrl,hrh,hol,hoh,hpu,hpv,hpuv⟩ := HRaw q hq
        exact ⟨hr,hu,hrl,hrh,hol,hoh,(by rw [hGamma q hq]; exact hGl),(by rw [hGamma q hq]; exact hGh),hpu,hpv,hpuv⟩)
    have ha₀ : (3/4:ℝ) ≤ α := hShift.2.2.2.1.le
    have hk := (firstStripPower_coefficient_uniform hΛ ha₀ ha₁).1
    have hβ : 0 < β := (Riid288.curveC_exponents ha₀ ha₁).2.1
    have hPsi : ContDiffOn ℝ 1 ψ P := by
      have hCurve (u : ℝ) (hu : u ∈ Icc uIn t) :
          (u,vCurve d Λ u) ∈ M.domain ∧ 0 < M.radius (u,vCurve d Λ u) ∧
            0 < partialV M.domain M.radius (u,vCurve d Λ u) := by
        let z := (u,vCurve d Λ u)
        obtain ⟨hz,_,_,_,_,_,_,_,_⟩ := hRows u hu
        have hUn := hu.2.trans_lt hht
        have hzneg : z.2 < 0 := by
          change vCurve (cEps (b0c n) eps) Λ u < 0
          rw [← Eps290.vCurveEps_eq_vCurve]
          exact vCurveEps_neg _ _ _ _ hΛ hd hUn
        have hMatch : vCurveEps (b0c n) Λ eps u = z.2 := congrFun (Eps290.vCurveEps_eq_vCurve _ _ _) u
        have hzS : z ∈ S := ⟨⟨hu.1,hu.2,hMatch.le,hzneg.le⟩,
          hMatch ▸ epsilon_curve_monotone hΛ hd hUn hht hu.2⟩
        have hFw : w (F z) = z := Prod.ext rfl (negativePowerChart_inverse hb.ne' hzneg)
        have hSize := (HRaw (F z) (mem_image_of_mem F hzS)).2.2.1
        change |u|/4 ≤ M.radius (w (F z)) at hSize
        rw [hFw] at hSize
        have hNu := (hIRad z hz).2
        exact ⟨hI hz,(div_pos (abs_pos.mpr hUn.ne) (by norm_num : (0:ℝ) < 4)).trans_le hSize,
          (by norm_num : (0:ℝ) < 1/4).trans_le hNu⟩
      have h₂ := gtContU_solution_two M.solution
      have hReg := (firstStrip_coveredScalarRegularity hΛ he.1 hIn ha₀ ha₁ h₂ M.relativeOpen
        (hSub.trans M.sub) hCurve).2.2.2.2
      have hEq : S ∩ M.domain = S := inter_eq_left.mpr hSub
      change ContDiffOn ℝ 2 ψ (F '' (S ∩ M.domain)) at hReg
      rw [hEq] at hReg
      exact hReg.of_le (by norm_num)
    have hShape : P = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t} :=
      firstStripPower_eq_realFirstStrip hΛ hd ha₁ hht
    have hEnergy :
        ∀ q ∈ P,
          let Q := {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC0 q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
          (∫ W in g (VC q.1)..g q.2, (partialV P' (ψ ∘ w') (q.1,W))^2) +
            (∫ z in F' '' Q, |z.1|⁻¹*(partialV P' (ψ ∘ w') z)^2 ∂(volume.prod volume)) ≤
              |q.1|^(RiiEps.energyOne m) ∧
          (∫ u in q.1..uC0 q.2, |u|^α*(partialU P' (ψ ∘ w') (u,g q.2))^2) ≤
              (1/2:ℝ)*|q.1|^(RiiEps.energyTwo m) := by
      have hTransfer := rr64b1_realFirstStripCorrectedEnergy (α := α) (m := m)
        (uIn := uIn) (f := ψ) (hleft.trans hRight) hht hβ hk hExt
        (fun x hx => (hChart x hx).1) (fun x hx => (hChart x hx).2.1)
      dsimp only at hTransfer
      rw [← hShape] at hTransfer
      intro q hq
      exact hTransfer hSol.2.1 hJP hPsi q hq (HEnergy q hq).1 (HEnergy q hq).2
    refine ⟨hExt,hJP,hEnd,hP',hEnergy,?_⟩
    intro q hq Uq W G uC
    obtain ⟨hr,hu,hrl,hrh,hol,hoh,hgl',hgh',hpu,hpv,hpuv⟩ := HFields q hq
    obtain ⟨hsmall,hlu,huu,hlv⟩ := HLapse q hq
    refine ⟨hr.trans (mul_le_mul_of_nonneg_right hLC (by positivity)),
      hu.trans (mul_le_mul_of_nonneg_right hLC (by positivity)),hrl,hrh,hol,hoh,hgl',hgh',
      hpu.trans (mul_le_mul_of_nonneg_right hBC (by positivity)),
      hpv.trans (mul_le_mul_of_nonneg_right hBC' (by positivity)),
      hpuv.trans (mul_le_mul_of_nonneg_right hBC' (by positivity)),
      hsmall.trans (mul_le_mul_of_nonneg_right hTC he.1.le),
      hlu.trans (mul_le_mul_of_nonneg_right hTC (by positivity)),
      huu.trans (mul_le_mul_of_nonneg_right hTC (by positivity)),
      hlv.trans (mul_le_mul_of_nonneg_right hTC (by positivity))⟩
end CriticalCollapse.RrChainD
