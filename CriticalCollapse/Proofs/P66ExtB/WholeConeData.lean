module

public import CriticalCollapse.Proofs.BnChainA.ConeDataGeometry
public import CriticalCollapse.Proofs.P66ExtB.PowerCoordinate

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 B0x287 Elem BnChainA

/-- P66-CORNER, P66-BOOTSTRAP L421–432. Transform the negative branch of
BN-02's logarithmic lapse identity to the barred chart used at the corner.
The original-chart lapse and radius slope acquire the same Jacobian. -/
theorem coneLogQuotient_from_paper_chart {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ b ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {O : ℝ → ℝ}
    (ha : a < 0) (hV₀ : 0 < V₀)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hb : b ∈ Ico a 0)
    (hLog : ∀ v ∈ Ico b 0,
      Real.log (O v / partialV (b0D a) (fun p => r (toUV n p)) (b,v)) =
        (1-ε)^2 * Real.log (paperLapse n Ω (b,v) /
          partialV (b0D a) (fun p => r (toUV n p)) (b,v)) + ε*(2-ε)*Real.log 2) :
    ∀ V ∈ Ico (b0VGamma n b) 0,
      let J := 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)
      Real.log (J*O (GammaCe.inverseOutgoingChart n V) /
        partialV (b0P n a V₀) r (b,V)) =
        (1-ε)^2*Real.log (Ω (b,V)/partialV (b0P n a V₀) r (b,V)) +
          ε*(2-ε)*Real.log 2 := by
  obtain ⟨_,hSlope⟩ := B0ChainB.paperChart_solutionAndPartialV hn ha hV₀ hSol
  intro V hV J
  have hn1 : 1 ≤ n := by omega
  let v := b0vOfV n V
  have hv : v < 0 := b0vOfV_neg hV.2
  have hChart : b0Vchart n v = V := b0Vchart_b0vOfV hn1 hV.2
  have hLower : b ≤ v := by
    apply (b0Vchart_le_iff hn1 hb.2 hv).mp
    rw [hChart]
    exact hV.1
  have hvCone : v ∈ Ico b 0 := ⟨hLower,hv⟩
  have hp : (b,v) ∈ b0D a := ⟨hb.1,hLower,hv⟩
  have hcast : ((2*n-1 : ℕ) : ℝ) = 2*(n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  have hJ : 0 < J := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos (mul_pos two_pos hnR)
      (Real.rpow_pos_of_pos (abs_pos.mpr hV.2.ne) _)
  have hd : partialV (b0D a) (fun p => r (toUV n p)) (b,v) =
      partialV (b0P n a V₀) r (b,V)/J := by
    simpa only [toUV,b0VGamma,hChart,J,hcast] using hSlope (b,v) hp
  have hω : paperLapse n Ω (b,v) = Ω (b,V)/J := by
    simp only [paperLapse,toUV,hChart,J,hcast]
  have he := hLog v hvCone
  rw [hd,hω,div_div_div_cancel_right₀ hJ.ne'] at he
  rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,← he,div_div_eq_mul_div,mul_comm (O v) J]

/-- P66-CORNER, P66-BOOTSTRAP L421–432. The two pieces of the actual
outgoing data have one logarithmic lapse quotient in the barred chart,
and their scalar and radius traces are the prescribed background traces
all the way down the negative part of the cone. -/
theorem coneData_barred_of_two_pieces {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ b ε VC : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {O OB R Phi G : ℝ → ℝ}
    (ha : a < 0) (hV₀ : 0 < V₀)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hb : b ∈ Ico a 0) (hVC : VC < 0)
    (hMinus : ∀ V ∈ Ico (b0VGamma n b) 0,
      R V = r (b,b0Vchart n (GammaCe.inverseOutgoingChart n V)) ∧
      Phi V = (1-ε)*φ (b,b0Vchart n (GammaCe.inverseOutgoingChart n V)) ∧
      G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n V))
    (hPlus : ∀ V ∈ Icc VC V₀,
      R V = r (b,V) ∧ Phi V = (1-ε)*φ (b,V) ∧ G V = OB V)
    (hLogMinus : ∀ v ∈ Ico b 0,
      Real.log (O v / partialV (b0D a) (fun p => r (toUV n p)) (b,v)) =
        (1-ε)^2 * Real.log (paperLapse n Ω (b,v) /
          partialV (b0D a) (fun p => r (toUV n p)) (b,v)) + ε*(2-ε)*Real.log 2)
    (hLogPlus : ∀ V ∈ Icc VC V₀,
      Real.log (OB V/partialV (b0P n a V₀) r (b,V)) =
        (1-ε)^2*Real.log (Ω (b,V)/partialV (b0P n a V₀) r (b,V)) + ε*(2-ε)*Real.log 2) :
    ∀ V ∈ Icc (b0VGamma n b) V₀,
      R V = r (b,V) ∧ Phi V = (1-ε)*φ (b,V) ∧
      Real.log (G V/partialV (b0P n a V₀) r (b,V)) =
        (1-ε)^2*Real.log (Ω (b,V)/partialV (b0P n a V₀) r (b,V)) +
          ε*(2-ε)*Real.log 2 := by
  intro V hV
  by_cases h : VC ≤ V
  · obtain ⟨hr,hφ,hG⟩ := hPlus V ⟨h,hV.2⟩
    exact ⟨hr,hφ,hG.symm ▸ hLogPlus V ⟨h,hV.2⟩⟩
  · have hv : V < 0 := (lt_of_not_ge h).trans hVC
    have hmem : V ∈ Ico (b0VGamma n b) 0 := ⟨hV.1,hv⟩
    have hChart := b0Vchart_b0vOfV (by omega : 1 ≤ n) hv
    obtain ⟨hr,hφ,hG⟩ := hMinus V hmem
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,hChart] at hr hφ
    refine ⟨hr,hφ,?_⟩
    rw [hG]
    exact coneLogQuotient_from_paper_chart hn ha hV₀ hSol hb hLogMinus V hmem


/-- P66-CORNER, TeX L.2686–2692. Identify the actual characteristic
traces with the smooth prescribed datum throughout the integral chart.
The left endpoint can be any point on the original cone below zero,
so this comparison includes the actual Region II strip endpoint. -/
theorem coneData_in_integral_chart {n : ℕ}
    {Λ a b V₀ lo ε q : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {R Phi G : ℝ → ℝ}
    (hb : b ∈ Ico a 0) (hV₀ : 0 < V₀) (hLo : lo ≤ 0) (hVertex : b0VGamma n b ≤ lo)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hSlope : ∀ V ∈ Icc lo V₀, 0 < partialV (b0P n a V₀) r (b,V))
    (hG : ∀ V ∈ Icc lo V₀, 0 < G V)
    (hData : ∀ V ∈ Icc lo V₀,
      R V = r (b,V) ∧ Phi V = (1-ε)*φ (b,V) ∧
      Real.log (G V/partialV (b0P n a V₀) r (b,V)) =
        (1-ε)^2*Real.log (Ω (b,V)/partialV (b0P n a V₀) r (b,V)) +
          ε*(2-ε)*Real.log 2) :
    let S := Icc lo V₀
    let γ := fun v => Ω (b,v)/derivWithin (fun t => r (b,t)) S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
    let T := Icc (F lo) (F V₀)
    let V := Function.invFunOn F S
    (∀ w ∈ T, Phi (V w) = (1-ε)*φ (b,V w) ∧ R (V w) = r (b,V w) ∧
      Real.log (G (V w)*derivWithin V T w) =
        -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V w))) := by
  intro S γ F T V
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (hLo.trans_lt hV₀)
  have hCone (v : ℝ) (hv : v ∈ S) : (b,v) ∈ b0P n a V₀ :=
    ⟨hb.1,hb.2,hVertex.trans hv.1,hv.2⟩
  have hr : ContDiffOn ℝ 4 (fun v => r (b,v)) S :=
    hSol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hCone
  have hΩ : ContDiffOn ℝ 3 (fun v => Ω (b,v)) S :=
    hSol.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hCone
  have hΩpos (v : ℝ) (hv : v ∈ S) : 0 < Ω (b,v) :=
    hSol.2.2.2.2.2.1 _ (hCone v hv)
  have hd (v : ℝ) (hv : v ∈ S) :
      derivWithin (fun t => r (b,t)) S v = partialV (b0P n a V₀) r (b,v) :=
    (B0.hasDerivWithinAt_vslice
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hCone v hv)) hCone).derivWithin
      (hU v hv)
  have hγpos : ∀ v ∈ S, 0 < γ v := by
    intro v hv
    dsimp [γ]
    rw [hd v hv]
    exact div_pos (hΩpos v hv) (hSlope v hv)
  have hγ : ContDiffOn ℝ 3 γ S :=
    hΩ.div (hr.derivWithin hU (by norm_num)) (by
      intro v hv
      rw [hd v hv]
      exact (hSlope v hv).ne')
  have hbpos : 0 < |b| := abs_pos.mpr hb.2.ne
  have hBase : 0 < 2*|b|^q := mul_pos two_pos (Real.rpow_pos_of_pos hbpos _)
  obtain ⟨_,_,_,_,hMap,_,_,_,_,hInv,_⟩ := powerCoordinate_chart hLo hV₀ hBase hγ hγpos
  intro w hw
  have hmem := hMap hw
  obtain ⟨hrw,hφw,hLog⟩ := hData (V w) hmem
  have hnorm := bn02_lapse_rescaling_algebra (hΩpos _ hmem) (hG _ hmem)
    (hSlope _ hmem) hbpos (a := q) hLog
  refine ⟨hφw,hrw,?_⟩
  rw [hInv w hw, Real.rpow_neg (div_nonneg hBase.le (hγpos _ hmem).le),
    ← div_eq_mul_inv]
  have hγeq : γ (V w) = Ω (b,V w)/partialV (b0P n a V₀) r (b,V w) := by
    dsimp [γ]
    rw [hd _ hmem]
  rw [hγeq,hnorm,Real.log_mul (Real.rpow_pos_of_pos hbpos _).ne'
    (hΩpos _ hmem).ne',Real.log_rpow hbpos]


/-- P66-CORNER, Definition 6.1 and TeX L.2686–2692. The actual
two-piece characteristic data and the positive-radius part of the
background cone give the normalized radius, scalar and lapse traces
on both sides of zero in the renormalized coordinate. -/
theorem p66ActualConeTrace_from_prescribed_data {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ lo ε VC : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {O OB R Phi G : ℝ → ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀) (hε : 0 < ε)
    (hb : uEps ε ∈ Ico a 0) (hVC : VC < 0) (hLo : lo ≤ 0)
    (hstart : uEps ε < GammaCe.inverseOutgoingChart n VC)
    (hVertex : b0VGamma n (uEps ε) ≤ lo)
    (hSol :
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
        partialV (b0P n a V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (hSlope : ∀ V ∈ Icc (b0VGamma n (uEps ε)) V₀,
      0 < partialV (b0P n a V₀) r (uEps ε,V)) :
    let b := uEps ε
    let rIn := fun v => r (b,b0Vchart n v)
    let phiIn := fun v => φ (b,b0Vchart n v)
    let rBar := fun v => r (b,v)
    let phiBar := fun v => φ (b,v)
    (∀ v ∈ Ico b 0, 0 < O v) → O b = 1 →
    (∀ v ∈ Ico b 0, HasDerivWithinAt (fun t => Real.log (O t))
      (Eps290.interiorLapseCoefficient b ε rIn phiIn v) (Ico b 0) v) →
    (∀ v ∈ Icc VC V₀, 0 < OB v) →
    OB VC = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n VC) →
    (∀ v ∈ Icc VC V₀, HasDerivWithinAt (fun t => Real.log (OB t))
      (Eps290.exteriorLapseCoefficient VC V₀ ε rBar phiBar v) (Icc VC V₀) v) →
    (∀ v ∈ Ico (b0VGamma n b) 0, R v = rIn (GammaCe.inverseOutgoingChart n v) ∧
      Phi v = (1-ε)*phiIn (GammaCe.inverseOutgoingChart n v) ∧
      G v = 2*(n : ℝ)*|v|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n v)) →
    (∀ v ∈ Icc VC V₀, R v = rBar v ∧ Phi v = (1-ε)*phiBar v ∧ G v = OB v) →
    (∀ v ∈ Icc (b0VGamma n b) V₀, 0 < G v) →
    let q := b0c n^2
    let S := Icc lo V₀
    let γ := fun v => Ω (b,v)/derivWithin rBar S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
    let T := Icc (F lo) (F V₀)
    let V := Function.invFunOn F S
    ∀ w ∈ T, Phi (V w) = (1-ε)*φ (b,V w) ∧ R (V w) = r (b,V w) ∧
      Real.log (G (V w)*derivWithin V T w) =
        -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V w)) := by
  intro b rIn phiIn rBar phiBar hOp hO0 hOd hOBp hOB0 hOBd hMinus hPlus hG
  have hn1 : 1 ≤ n := by omega
  have hvC : b0vOfV n VC < 0 := b0vOfV_neg hVC
  have hLVC : b0VGamma n b ≤ VC := by
    have hv := (b0Vchart_le_iff hn1 hb.2 hvC).mpr
      (by simpa only [GammaCe.inverseOutgoingChart_eq_b0vOfV] using hstart.le)
    rwa [b0Vchart_b0vOfV hn1 hVC] at hv
  have hPos (v : ℝ) (hv : v ∈ Icc VC V₀) : (b,v) ∈ b0P n a V₀ :=
    ⟨hb.1,hb.2,hLVC.trans hv.1,hv.2⟩
  have hDr : ∀ v ∈ Icc VC V₀, 0 < derivWithin rBar (Icc VC V₀) v := by
    intro v hv
    have hd := B0.hasDerivWithinAt_vslice
      (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hPos v hv)) hPos
    rw [hd.derivWithin (uniqueDiffOn_Icc (hVC.trans hV₀) v hv)]
    exact hSlope v ⟨hLVC.trans hv.1,hv.2⟩
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ ha hV₀ hSol
  obtain ⟨⟨hLogMinus,hLogPlus⟩,_,_⟩ :=
    bn02_background_cone_formulas hn ha hV₀ hε hb hVC hstart hSol hMono
      hOp hO0 hOd hOBp hOB0 hOBd hDr
  have hData := coneData_barred_of_two_pieces hn ha hV₀ hSol.1 hb hVC
    hMinus hPlus hLogMinus hLogPlus
  exact coneData_in_integral_chart (q := b0c n^2) hb hV₀ hLo hVertex hSol.1
    (fun v hv => hSlope v ⟨hVertex.trans hv.1,hv.2⟩)
    (fun v hv => hG v ⟨hVertex.trans hv.1,hv.2⟩)
    (fun v hv => hData v ⟨hVertex.trans hv.1,hv.2⟩)

end CriticalCollapse.P66ExtB
