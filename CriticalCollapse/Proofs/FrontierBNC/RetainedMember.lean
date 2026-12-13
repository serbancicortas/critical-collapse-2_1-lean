module

public import CriticalCollapse.Proofs.BnChainB.StandingBackwardRadius
public import CriticalCollapse.Proofs.BnChainC.PrescribedCornerChart
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.BnChainC.ExplicitConeData
public import CriticalCollapse.Proofs.BnChainE.CommonBackground
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set B0 B0x287 B0ChainB BnChainA BnChainB BnChainC BnChainE DoubleNull
  Elem Eps290 GammaCe Gcc258 Geom GtCt14 Bnc181 P51x289

/-- Def. 6.1, in the original barred
coordinate. The centre-chart Jacobian cancels from the lapse-to-slope
ratio, and the remaining Jacobian converts the radius slope.
The same expression is valid at zero by the nonnegative branch. -/
private theorem physicalConeLapse_oldV {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ ε : ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ)
    (hmono : ∀ p ∈ b0D uIn, (1:ℝ)/2 ≤
      partialV (b0D uIn) (fun q => r (toUV n q)) p)
    (hExt : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    {p : ℝ × ℝ} (hpD : p ∈ b0P n uIn V0) :
    let s := partialV (b0P n uIn V0) r
    0 < s p ∧ (p.1 = uEps ε →
      bnc09PhysicalConeLapse n uIn V0 ε Ω2 r p.2 =
      Real.exp ((1-ε)^2 * Real.log (Ω2 p / s p) +
        Real.log (s p) + ε*(2-ε)*Real.log 2)) := by
  intro s
  by_cases hV : p.2 < 0
  · let v := b0vOfV n p.2
    have hn1 : 1 ≤ n := by omega
    have hv : v < 0 := b0vOfV_neg hV
    have he : b0Vchart n v = p.2 := b0Vchart_b0vOfV hn1 hV
    have hpv : (p.1,v) ∈ b0D uIn :=
      ⟨hpD.1,(b0Vchart_le_iff hn1 hpD.2.1 hv).mp (he ▸ hpD.2.2.1),hv⟩
    let J := 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)
    have hJ : 0 < J := mul_pos (by exact_mod_cast (show 0 < 2*n by omega))
      (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)
    have hsI := (Prio9.bn06_backgroundChart hn huIn hV0 hs).2.1 (p.1,v) hpv
    change partialV (b0D uIn) (fun q => r (toUV n q)) (p.1,v) =
      partialV (b0P n uIn V0) r (p.1,b0Vchart n v) /
        (2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1)) at hsI
    rw [he,Prod.mk.eta] at hsI
    change _ = s p / J at hsI
    have hsp : 0 < s p := by
      apply (div_pos_iff_of_pos_right hJ).mp
      rw [← hsI]
      linarith [hmono (p.1,v) hpv]
    refine ⟨hsp,?_⟩
    intro ha
    have hpaper : paperLapse n Ω2 (p.1,v) = Ω2 p / J := by
      change Ω2 (p.1,b0Vchart n v) / (2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1)) = _
      rw [he,Prod.mk.eta]
    rw [bnc09PhysicalConeLapse,ite_eq_left hV]
    simp only [GammaCe.inverseOutgoingChart_eq_b0vOfV,← ha,← show v = b0vOfV n p.2 from rfl]
    rw [hpaper,hsI,div_div_div_cancel_right₀ hJ.ne',
      Real.log_div hsp.ne' hJ.ne']
    change J * Real.exp _ = _
    rw [show (1-ε)^2*Real.log (Ω2 p/s p)+(Real.log (s p)-Real.log J)+ε*(2-ε)*Real.log 2 =
      ((1-ε)^2*Real.log (Ω2 p/s p)+Real.log (s p)+ε*(2-ε)*Real.log 2)-Real.log J by ring,
      Real.exp_sub,Real.exp_log hJ]
    field_simp
  · have hE : p ∈ regionExt uIn V0 := ⟨hpD.1,hpD.2.1,le_of_not_gt hV,hpD.2.2.2⟩
    have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 :=
      fun q hq => ⟨hq.1,hq.2.1,(b0Vchart_neg hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
    refine ⟨?_,?_⟩
    · change 0 < partialV (b0P n uIn V0) r p
      rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) hE
        (hs.2.2.2.1.differentiableOn (by norm_num) p hpD)]
      exact (hExt p hE).2.trans_le (hExt p hE).1
    · intro ha
      rw [bnc09PhysicalConeLapse,ite_eq_right hV,← ha,Prod.mk.eta]

/-- Def. 6.1. The same old-coordinate
vertex normalization fixes the physical lapse on the whole retained cone
by the frozen Raychaudhuri equation, including the seam at zero. -/
private theorem prescribed_physical_cone_lapse
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 ε B κ : ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (ht : uEps ε ∈ Ico uIn 0) (hB : B ∈ Icc 0 V0)
    {Ω2 rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hBackground :
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rbg (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u, b0VGamma n u) = 0 ∧
        φbg (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hMono : ∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => rbg (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * rbg (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => rbg (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV n p))
    (hExt : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) :
    let t := uEps ε
    let L := b0VGamma n t
    let P := bndRetainedOldV n uIn t B
    IsDoubleNullSolution 3 Λ P Ω r φ →
    (∀ V ∈ Icc L B, r (t,V) = rbg (t,V) ∧ φ (t,V) = (1-ε) * φbg (t,V)) →
    Ω (t,L) = 2 * (n : ℝ) * |L| ^ (2 * (n : ℝ) - 1) →
    EqOn (fun V => Ω (t,V)) (bnc09PhysicalConeLapse n uIn V0 ε Ω2 rbg) (Icc L B) := by
  intro t L P hSol hData hVertex
  let D := b0P n uIn V0
  let I := Icc L B
  let J := 2 * (n : ℝ) * |L| ^ (2 * (n : ℝ) - 1)
  let s := fun v => partialV D rbg (t,v)
  let sε := fun v => partialV P r (t,v)
  have hL : L < 0 := b0Vchart_neg ht.2
  have hLB : L < B := hL.trans_le hB.1
  have hCone (V : ℝ) (hV : V ∈ I) : (t,V) ∈ D :=
    ⟨ht.1,ht.2,hV.1,hV.2.trans hB.2⟩
  have hConeε (V : ℝ) (hV : V ∈ I) : (t,V) ∈ P := ⟨ht.1,le_rfl,hV⟩
  have hPower (V : ℝ) (hV : V ∈ I) :=
    physicalConeLapse_oldV (ε := ε) hn huIn hV0 hBackground.1
      (fun p hp => (hMono p hp).2.1) hExt (hCone V hV)
  have hPos (V : ℝ) (hV : V ∈ I) : 0 < s V := (hPower V hV).1
  have hSlope (V : ℝ) (hV : V ∈ I) : sε V = s V := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data hLB hCone hConeε
      (hBackground.1.2.2.2.1.differentiableOn (by norm_num))
      (hSol.2.2.2.1.differentiableOn (by norm_num)) (c := 1)
      (fun v hv => by rw [one_mul]; exact (hData v hv).1) hV
  have hGrad (V : ℝ) (hV : V ∈ I) :
      partialV P φ (t,V) = (1-ε) * partialV D φbg (t,V) :=
    partialV_eq_of_scaled_cone_data hLB hCone hConeε
      (hBackground.1.2.2.2.2.1.differentiableOn (by norm_num))
      (hSol.2.2.2.2.1.differentiableOn (by norm_num)) (fun v hv => (hData v hv).2) hV
  let f := fun V => Real.log (Ω (t,V)/sε V)
  let g := fun V => (1-ε)^2 * Real.log (Ω2 (t,V)/s V) + ε*(2-ε)*Real.log 2
  let q := fun V => (1-ε)^2 * (rbg (t,V) * (partialV D φbg (t,V))^2 / s V)
  have df (V : ℝ) (hV : V ∈ I) : HasDerivWithinAt f (q V) I V := by
    have hd := solution_logGamma_derivative hSol hConeε
      (fun v hv => by
        change 0 < sε v
        rw [hSlope v hv]
        exact hPos v hv) hV
    change HasDerivWithinAt f (r (t,V) * (partialV P φ (t,V))^2 / sε V) I V at hd
    rw [(hData V hV).1,hGrad V hV,hSlope V hV] at hd
    convert hd using 1
    dsimp [q]
    ring
  have dg (V : ℝ) (hV : V ∈ I) : HasDerivWithinAt g (q V) I V := by
    have hd := solution_logGamma_derivative hBackground.1 hCone hPos hV
    simpa only [g,q,add_comm] using
      ((hd.const_mul ((1-ε)^2)).const_add (ε*(2-ε)*Real.log 2))
  obtain ⟨hPaper,hPV,hMass⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hBackground.1
  have hCentre := Prio9.bn06_backgroundCentreData (GtMisc.gt19_solution_two hPaper)
    (fun u hu => by simpa only [toUV,b0VGamma] using (hBackground.2.2 u hu).1)
    (fun u hu => by
      rw [hPV (u,u) ⟨hu.1,le_rfl,hu.2⟩]
      exact (hBackground.2.2 u hu).2.2.2)
    (fun u hu => by
      rw [hMass (u,u) ⟨hu.1,le_rfl,hu.2⟩]
      exact (hBackground.2.2 u hu).2.1)
    (fun u hu => by simpa only [toUV,b0VGamma] using (hBackground.2.2 u hu).2.2.1)
    (fun p hp => (hMono p hp).2.2)
  have hPaperLapse : Ω2 (t,L)/J = 1 := hCentre.2 (t,t) ⟨ht.1,le_rfl,ht.2⟩ rfl |>.2.2.2.2.1
  have hPaperSlope : s L / J = 1/2 := (hBackground.2.2 t ht).2.2.2
  have hJ : 0 < J := mul_pos (by exact_mod_cast (show 0 < 2*n by omega))
    (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _)
  have hBgVertex : Ω2 (t,L) = J := by
    simpa only [one_mul] using (div_eq_iff hJ.ne').mp hPaperLapse
  have hSL : s L = J/2 := by
    have hh := (div_eq_iff hJ.ne').mp hPaperSlope
    linarith
  have hInit : f L = g L := by
    have hLI : L ∈ I := ⟨le_rfl,hLB.le⟩
    have hRatio : J/(J/2) = 2 := by field_simp
    dsimp only [f,g]
    rw [hSlope L hLI,hSL,hVertex,hBgVertex]
    change Real.log (J / (J/2)) = _
    rw [hRatio]
    ring
  have hLog : ∀ V ∈ I, f V = g V :=
    eq_of_has_deriv_right_eq
      (fun V hV => (df V (Ico_subset_Icc_self hV)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hV))
      (fun V hV => (dg V (Ico_subset_Icc_self hV)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hV))
      (fun V hV => (df V hV).continuousWithinAt)
      (fun V hV => (dg V hV).continuousWithinAt) hInit
  intro V hV
  have hs := hPos V hV
  have hΩ := hSol.2.2.2.2.2.1 (t,V) (hConeε V hV)
  have hEq := hLog V hV
  change Real.log (Ω (t,V) / sε V) = g V at hEq
  rw [hSlope V hV,Real.log_div hΩ.ne' hs.ne'] at hEq
  have hexp := congrArg Real.exp (eq_add_of_sub_eq hEq)
  rw [Real.exp_log hΩ] at hexp
  change Ω (t,V) = bnc09PhysicalConeLapse n uIn V0 ε Ω2 rbg V
  calc
    Ω (t,V) = Real.exp (g V + Real.log (s V)) := hexp
    _ = bnc09PhysicalConeLapse n uIn V0 ε Ω2 rbg V := by
      rw [(hPower V hV).2 rfl]
      dsimp [g,s,D]
      congr 1
      ring

/-- Graph nodes BNC-06 and BND-EXT. In the fixed common chart the actual standing
BN-05 member takes the closed Def. 6.1 top data, has normalized centre
data and has positive outgoing slope on the entire retained polygon. -/
theorem retainedMemberInCommonChart
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (C C_I C_H : ℝ) (hC : 0 < C) (hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    ∀ (_hB0Bg :
(IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * r (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ r (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn r Vflat / 2
      let rBg := gaugeF uIn r V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 r φ ρ =
        φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV r p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |r p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
        |dU r p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV r p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (r (toUV n p))*partialV RI (φ ∘ toUV n) p /
           partialV RI (r ∘ toUV n) p
       let phiC := fun u => φ (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φ p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) r p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))),
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F₀.lapse Ω2 →
    localCkLimit 4 uIn V0 F₀.radius r →
    localCkLimit 3 uIn V0 F₀.scalar φ →
    ∃ δ > 0,
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    ∀ {εa εb : ℝ}, εa ≤ εb → Icc εa εb ⊆ Ioo 0 (min δ (eps1 uIn)) →
    let vStar := uEps εa / 4
    let H := bnc01CommonCoordinate n vStar
    ∀ ε ∈ Icc εa εb,
    let t := uEps ε
    let Vcut := Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let X := H Vcut
    let J := Icc (b0VGamma n uIn) Vcut
    let F := Function.invFunOn H J
    let D := bnc04Domain uIn t X
    Vcut ∈ Icc 0 V0 ∧
    ∃ s ∈ Ioo t 0, ∃ ΩH rH φH : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (kM uIn t (bnc01CommonCoordinate n s Vcut)) ΩH rH φH ∧
      let χ := bnc01CommonCoordinate n s ∘ F
      let ΩB := paperChartLapse (Icc uIn X) χ ΩH
      let rB := paperChartField χ rH
      let φB := paperChartField χ φH
      IsDoubleNullSolution 3 Λ D ΩB rB φB ∧
      (∀ p ∈ D ∩ centerLine,
        rB p = 0 ∧ partialV D rB p = 1/2 ∧ ΩB p = 1 ∧
          φB p = (1-ε)*phiCenterLog (b0c n) p.1) ∧
      t < X ∧
      (∀ p ∈ D, 0 < partialV D rB p) ∧
      ∀ ξ ∈ Icc t X,
        ΩB (t,ξ) = derivWithin F (Icc t X) ξ * bnc09PhysicalConeLapse n uIn V0 ε Ω2 r (F ξ) ∧
        rB (t,ξ) = r (t,F ξ) ∧ φB (t,ξ) = (1-ε)*φ (t,F ξ) := by
  obtain ⟨U,hU,Vstar,hVstar,hFamily⟩ :=
    bn05_bncdR_on_standing_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  refine ⟨min U (1/2),lt_min hU (by norm_num),Vstar,hVstar,?_⟩
  intro uIn hu
  have huU : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U (1/2))).trans_lt hu.1,hu.2⟩
  have hu₁ : -1 < uIn := by
    have := (neg_le_neg (min_le_right U (1/2))).trans_lt hu.1
    linarith
  obtain ⟨_,_,hMember⟩ := hFamily uIn huU
  intro V0 hV0 Ω2 r φ hBG B F₀ hLapse hRadius hScalar
  obtain ⟨δ,hδ,hMember⟩ := hMember V0 hV0 Ω2 r φ hBG B F₀ hLapse hRadius hScalar
  refine ⟨δ,hδ,?_⟩
  intro Wret εa εb hab hRange vStar H ε hε t Vcut X J F D
  have hn₁ : 1 ≤ n := by omega
  have hεpos := (hRange hε).1
  have hεapos := (hRange ⟨le_rfl,hab⟩).1
  have htneg : t < 0 := uEps_neg hεpos
  have ht : uIn < t :=
    ((bn01_between_iff hu.2 hu₁ hεpos).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1
  have hvStar : vStar < 0 := div_neg_of_neg_of_pos (uEps_neg hεapos) (by norm_num)
  have htStar : t ≤ vStar := by
    have h := bn01_strictAntiOn.antitoneOn hεapos hεpos hε.1
    change uEps ε ≤ uEps εa / 4
    linarith [uEps_neg hεapos]
  have hJ : Icc εa εb ⊆ Ioo 0 δ := fun e he =>
    ⟨(hRange he).1,(hRange he).2.trans_le (min_le_left _ _)⟩
  obtain ⟨_,_,_,_,_,_,hMembers⟩ :=
    hMember (Icc εa εb) isCompact_Icc ⟨εa,le_rfl,hab⟩ hJ
  obtain ⟨s,hs,K,O,G,XL,d,_,_,_,Γ,_,hO,hG,_,hVcut,hOld,hPhysical,hData,_,_,_,
    hCentre,_,_,_,_,_⟩ := hMembers ε hε
  let H₁ := bnc01CommonCoordinate n s
  let J₀ := Icc (b0VGamma n uIn) V0
  let χ₁ := Γ ∘ Function.invFunOn H₁ J₀
  let ΩH := paperChartLapse (Icc uIn (H₁ V0)) χ₁ d.lapse
  let rH := paperChartField χ₁ d.radius
  let φH := paperChartField χ₁ d.scalar
  let ΩV := paperChartLapse J₀ Γ d.lapse
  let rV := paperChartField Γ d.radius
  let φV := paperChartField Γ d.scalar
  let χ := H₁ ∘ F
  let ΩB := paperChartLapse (Icc uIn X) χ ΩH
  let rB := paperChartField χ rH
  let φB := paperChartField χ φH
  let datum := fun u => (1-ε)*phiCenterLog (b0c n) u
  have hX : t < X := by
    change t < H Vcut
    rw [← (show H (b0VGamma n t) = t from bnc01_common_centre hn₁ hvStar htStar)]
    exact (bnc01_common_smooth hn₁ hvStar).2.1 ((b0Vchart_neg htneg).trans_le hVcut.1)
  obtain ⟨hSol,hCent,_⟩ := bn05_change_common_chart_at_centre hn₁ ht hs.1.le
    htStar hs.2 hvStar hVcut.1 ΩH rH φH datum hOld hCentre
  change IsDoubleNullSolution 3 Λ D ΩB rB φB at hSol
  have hTopVertex : ΩV (t,b0VGamma n t) =
      2 * (n : ℝ) * |b0VGamma n t| ^ (2 * (n : ℝ) - 1) := by
    have hVertex : ΩV (t,b0VGamma n t) = G (b0VGamma n t) :=
      (hData _ ⟨le_rfl,(b0Vchart_neg htneg).le.trans hVcut.1⟩).2.1
    rw [hVertex,
      hG _ ⟨le_rfl,b0Vchart_neg htneg⟩,GammaCe.inverseOutgoingChart_eq_b0vOfV]
    change _ * O (b0vOfV n (b0Vchart n t)) = _
    rw [b0vOfV_b0Vchart hn htneg,hO,mul_one]
    have hcast : ((2*n-1 : ℕ) : ℝ) = 2*(n : ℝ)-1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
  have hTrace := prescribed_physical_cone_lapse hn hu.2 hV0.1
    (κ := kappaLN n (b0c n) Λ) ⟨ht.le,htneg⟩ hVcut hBG.1 hBG.2.1 hBG.2.2.1 hPhysical
    (fun V hV => ⟨(hData V hV).1,(hData V hV).2.2⟩) hTopVertex
  have hJ : b0VGamma n uIn < Vcut := (b0Vchart_neg hu.2).trans_le hVcut.1
  have hChart := (bnc01_common_compact_charts hn₁ hvStar hJ).1
  change IsIncrDiffeoOn 4 H F J (Icc (H (b0VGamma n uIn)) X) at hChart
  rw [show H (b0VGamma n uIn)=uIn from bnc01_common_centre hn₁ hvStar (ht.le.trans htStar)] at hChart
  have hMaps : MapsTo F (Icc t X) (Icc (b0VGamma n t) Vcut) := by
    intro ξ hξ
    have hξ' : ξ ∈ Icc uIn X := ⟨ht.le.trans hξ.1,hξ.2⟩
    refine ⟨(bnc01_common_smooth hn₁ hvStar).2.1.le_iff_le.mp ?_,
      (hChart.mapsTo_inv hξ').2⟩
    change H (b0VGamma n t) ≤ H (F ξ)
    rw [show H (b0VGamma n t)=t from bnc01_common_centre hn₁ hvStar htStar,hChart.rightInvOn hξ']
    exact hξ.1
  have hOldTop : ∀ V ∈ Icc (b0VGamma n t) Vcut, 0 < ΩV (t,V) := by
    intro V hV
    exact hPhysical.2.2.2.2.2.1 _ ⟨ht.le,le_rfl,hV⟩
  have hDataB (ξ : ℝ) (hξ : ξ ∈ Icc t X) :
      ΩB (t,ξ) = derivWithin F (Icc t X) ξ * bnc09PhysicalConeLapse n uIn V0 ε Ω2 r (F ξ) ∧
      rB (t,ξ) = r (t,F ξ) ∧ φB (t,ξ) = (1-ε)*φ (t,F ξ) := by
    obtain ⟨hΩ,hr,hφ⟩ := bnc09_prescribed_rechart_trace hn₁ ht hs.2 hs.1.le
      hvStar htStar hVcut.1 hVcut.2 (Γ := Γ) (Ω := d.lapse) (r := d.radius)
      (φ := d.scalar) hOldTop ξ hξ
    refine ⟨hΩ.trans (congrArg (fun y => derivWithin F (Icc t X) ξ * y) (hTrace (hMaps hξ))), ?_, ?_⟩
    · exact hr.trans ((hData (F ξ) (hMaps hξ)).1)
    · exact hφ.trans ((hData (F ξ) (hMaps hξ)).2.2)
  have hCen : ∀ p ∈ D ∩ centerLine,
      rB p = 0 ∧ partialV D rB p = 1/2 ∧ ΩB p = 1 ∧ φB p = datum p.1 := by
    rintro ⟨u,v⟩ ⟨hp,he⟩
    change u = v at he
    subst v
    obtain ⟨hr,hΩ,hd,_,hφ⟩ := hCent u ⟨hp.1,hp.2.1⟩
    exact ⟨hr,hd,hΩ,hφ⟩
  have hBgSlope := bndData_background_slope hn hu.2 hV0.1 hBG.1.1
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1)
  have hBgMaps : MapsTo (fun ξ : ℝ => (t,F ξ)) (Icc t X) (b0P n uIn V0) :=
    fun ξ hξ => ⟨ht.le,htneg,(hMaps hξ).1,(hMaps hξ).2.trans hVcut.2⟩
  have hTopPos (ξ : ℝ) (hξ : ξ ∈ Icc t X) :
      0 < derivWithin (fun v => rB (t,v)) (Icc t X) ξ := by
    have hξ' : ξ ∈ Icc uIn X := ⟨ht.le.trans hξ.1,hξ.2⟩
    have hU := uniqueDiffOn_Icc hX ξ hξ
    have hdiff := (hChart.contDiffOn_inv.differentiableOn (by norm_num) ξ hξ').hasDerivWithinAt
    have hF := (hdiff.mono (Icc_subset_Icc_left ht.le))
    have hder := (hBG.1.1.2.2.2.1.differentiableOn (by norm_num) _ (hBgMaps hξ)).hasFDerivWithinAt
    have hcomp := hder.comp_hasDerivWithinAt ξ ((hasDerivWithinAt_const ξ (Icc t X) t).prodMk hF) hBgMaps
    have hEq : EqOn (fun v => rB (t,v)) (fun v => r (t,F v)) (Icc t X) :=
      fun v hv => (hDataB v hv).2.1
    have hderiv := (show HasDerivWithinAt (fun v => r (t,F v)) _ (Icc t X) ξ from hcomp).derivWithin hU
    rw [derivWithin_congr hEq (hEq hξ),hderiv]
    change 0 < fderivWithin ℝ r (b0P n uIn V0) (t,F ξ) (0,derivWithin F (Icc uIn X) ξ)
    rw [show (0,derivWithin F (Icc uIn X) ξ) =
      derivWithin F (Icc uIn X) ξ • ((0,1) : ℝ × ℝ) by simp, map_smul]
    exact mul_pos (hChart.symm.derivWithin_pos (by norm_num) hξ') (hBgSlope _ (hBgMaps hξ))
  have hmaps : MapsTo (fun ξ : ℝ => (t,ξ)) (Icc t X) D :=
    fun _ hξ => ⟨ht.le,le_rfl,hξ⟩
  have hR := hSol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmaps
  obtain ⟨ξ₀,hξ₀,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hX.le)
    (hR.continuousOn_derivWithin (uniqueDiffOn_Icc hX) (by norm_num))
  have hMinPos := hTopPos ξ₀ hξ₀
  have hLower := Tr215.bndPosp hΛ ht hX hMinPos hSol (fun p hp hc => hCen p ⟨hp,hc⟩) hMin
  have hRPos : ∀ p ∈ D, 0 < partialV D rB p :=
    fun p hp => (lt_min (by norm_num) hMinPos).trans_le (hLower p hp).2
  exact ⟨hVcut,s,hs,ΩH,rH,φH,hOld,hSol,hCen,hX,hRPos,hDataB⟩

end CriticalCollapse.FrontierBNC
