module

public import CriticalCollapse.Proofs.CtxHol3.Full
public import CriticalCollapse.Proofs.CtxHol.Finiteness
public import CriticalCollapse.Proofs.Pers259.ConeTrace

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt Loc4b ZClass CtxHol
open scoped ENNReal

/-- Graph node GT-CT-CEXT#stage2, HOL application on Q
: compactness discharges all low-order HOL caps
on a closed rectangle away from r=0. Thus finite characteristic
second-order Holder inputs imply the actual interior Holder estimate.
No uniformity in the chosen extension width is asserted. -/
theorem hol_interior_finite {Λ α u0 u1 v0 v1 : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u0 < u1) (hv : v0 < v1) (hα : 1/2 < α ∧ α < 1)
    (hs : IsDoubleNullSolution 2 Λ (Icc u0 u1 ×ˢ Icc v0 v1) Ω r φ)
    (hr : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1, 0 < r p)
    (he : edgeTwo α u0 u1 v0 v1 Ω r φ < ⊤) :
    interiorHolder 2 α (Icc u0 u1 ×ˢ Icc v0 v1) Ω r φ < ⊤ := by
  let Q := Icc u0 u1 ×ˢ Icc v0 v1
  have hc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ := hs.2.1
  have hΩ := hs.2.2.1
  have hrr := hs.2.2.2.1
  have hφ := hs.2.2.2.2.1
  have hω := hΩ.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hQt := uniqueDiffOn_rhoTDomain hQ
  have hct := GC3.rhoTDomain_compact hc
  let P := derivativeSup 1 (rhoTDomain Q) (pullbackRhoT φ)
  let W := derivativeSup 1 (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p)))
  let A := derivativeSup 1 (rhoTDomain Q) (pullbackRhoT r)
  let B := derivativeSup 2 (rhoTDomain Q) (pullbackRhoT r)
  let C := supNorm Q r
  let E := supNorm Q (fun p => Real.exp |Real.log (Ω p)|)
  have hP : P < ⊤ := ctxHol_derivativeSup_finite hQt hct 1
    (contDiffOn_pullbackRhoT (hφ.of_le (by norm_num)))
  have hW : W < ⊤ := ctxHol_derivativeSup_finite hQt hct 1
    (contDiffOn_pullbackRhoT (hω.of_le (by norm_num)))
  have hA : A < ⊤ := ctxHol_derivativeSup_finite hQt hct 1
    (contDiffOn_pullbackRhoT (hrr.of_le (by norm_num)))
  have hB : B < ⊤ := ctxHol_derivativeSup_finite hQt hct 2
    (contDiffOn_pullbackRhoT (hrr.of_le (by norm_num)))
  have hsup {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f Q) : supNorm Q f < ⊤ := by
    obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn hf
    exact (supNorm_le_ofReal (fun p hp => by simpa only [Real.norm_eq_abs] using hN p hp)).trans_lt
      ENNReal.ofReal_lt_top
  have hC : C < ⊤ := hsup hrr.continuousOn
  have hE : E < ⊤ := hsup (Real.continuous_exp.comp_continuousOn hω.continuousOn.abs)
  let k := 1+|Λ|+P.toReal+W.toReal+A.toReal+B.toReal+C.toReal+E.toReal
  have hPn : 0 ≤ P.toReal := ENNReal.toReal_nonneg
  have hWn : 0 ≤ W.toReal := ENNReal.toReal_nonneg
  have hAn : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hBn : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  have hCn : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have hEn : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  have hLn := abs_nonneg Λ
  have hk1 : 1 ≤ k := by dsimp [k]; linarith
  have hkΛ : |Λ| ≤ k := by dsimp [k]; linarith
  have hkP : P.toReal ≤ k := by dsimp [k]; linarith
  have hkW : W.toReal ≤ k := by dsimp [k]; linarith
  have hkA : A.toReal ≤ k := by dsimp [k]; linarith
  have hkB : B.toReal ≤ k := by dsimp [k]; linarith
  have hkC : C.toReal ≤ k := by dsimp [k]; linarith
  have hkE : E.toReal ≤ k := by dsimp [k]; linarith
  have hcap {x : ℝ≥0∞} (hx : x < ⊤) (hxr : x.toReal ≤ k) : x ≤ ENNReal.ofReal k := by
    rw [← ENNReal.ofReal_toReal hx.ne]
    exact ENNReal.ofReal_le_ofReal hxr
  have hne : Q.Nonempty := ⟨(u0,v0),⟨⟨le_rfl,hu.le⟩,⟨le_rfl,hv.le⟩⟩⟩
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hne hrr.continuousOn
  have hrp : 0 < r p := hr p hp
  have hbase : BaseBounds Λ (r p) k Q Ω r φ :=
    ⟨hk1,hkΛ,(fun q hq => hmin hq),hcap hP hkP,hcap hW hkW,
      hcap hA hkA,hcap hB hkB,hcap hC hkC,hcap hE hkE⟩
  obtain ⟨C1,C2,hC1,hC2,hhol⟩ :=
    (ctxHol |Λ| (r p) k hrp).2 ((u1-u0)+(v1-v0)) (by linarith)
  have hbox : Icc u0 (u0+(u1-u0)) ×ˢ Icc v0 (v0+(v1-v0)) = Q := by
    simp only [add_sub_cancel]
    rfl
  have hh := hhol Λ le_rfl α hα.1 hα.2 u0 v0 (u1-u0) (v1-v0)
    (by linarith) (by linarith) le_rfl Ω r φ
  dsimp only at hh
  rw [hbox] at hh
  have hout := (hh hs hbase).2.2
  simp only [add_sub_cancel] at hout
  exact hout.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp,
      ctxHol_edgeTwoSup_finite hu hv hs⟩,he⟩))

end CriticalCollapse.Upg277
