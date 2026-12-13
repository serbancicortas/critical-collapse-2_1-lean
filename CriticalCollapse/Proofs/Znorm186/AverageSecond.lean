module

public import CriticalCollapse.Proofs.Znorm186.Algebra
public import CriticalCollapse.Proofs.ReadyD179.Words

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull
open Abel Flat
open scoped ENNReal

/-- Graph nodes C3X-H2, CTX-MT2:
within-domain partials commute with the rho average, with one extra
weight for a radial derivative. -/
theorem pd_avgI {t₀ δ : ℝ} (hδ : 0 < δ) (a : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) (j : Bool) :
    EqOn (pd (deltaJ t₀ δ) j (avgI a f))
      (avgI (a+(if j then 1 else 0)) (pd (deltaJ t₀ δ) j f)) (deltaJ t₀ δ) := by
  intro p hp
  cases j
  · simpa only [Bool.false_eq_true,ite_false,Nat.add_zero,pd] using
      partialV_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
        (rhoStar_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ) a hf hp
  · exact partialU_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
      (rhoStar_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ) a hf hp

/-- Graph nodes C3X-H2, CTX-MT2:
every second derivative of R is the appropriately weighted average
of a third radius derivative, including at rho=0. -/
theorem avgRadius_second_formula {t₀ δ : ℝ} (hδ : 0 < δ)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ)) (i j : Bool) :
    EqOn (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (loc4R t₀ δ r)))
      (avgI ((if j then 1 else 0)+(if i then 1 else 0))
        (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (pd (deltaJ t₀ δ) true r))))
      (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hrρ : ContDiffOn ℝ 2 (pd D true r) D := GC3.pd_contDiffOn hu hr true
  have hfirst : EqOn (pd D j (loc4R t₀ δ r))
      (avgI (if j then 1 else 0) (pd D j (pd D true r))) D := by
    rw [loc4R_eq_avgI]
    simpa [pd,D] using pd_avgI hδ 0 (hrρ.of_le (by norm_num)) j
  intro p hp
  rw [GC3.pd_congr hfirst i hp]
  exact pd_avgI hδ (if j then 1 else 0) (GC3.pd_contDiffOn hu hrρ j) i hp

/-- Graph nodes C3X-H2, C3X-H3 (301): a chosen
ordered third radius derivative is bounded by the exact source maximum. -/
theorem zSemi_third_le_zTop {D : Set (ℝ × ℝ)} {α : ℝ} {r : ℝ × ℝ → ℝ}
    (i j k : Bool) : zSemi α D (pd D i (pd D j (pd D k r))) ≤ zTop 3 α D r := by
  have hh := zSemi_le_zTop (f := r) (α := α) (Ω := D)
    (fun b : Fin 3 => if b = 0 then k else if b = 1 then j else i)
  have he : List.ofFn (fun b : Fin 3 => if b = 0 then k else if b = 1 then j else i) = [k,j,i] := by
    simp [List.ofFn_succ]
  rw [he,flatWord_three] at hh
  exact hh

/-- Graph nodes C3X-H2, CTX-MT2:
the actual second averaged-radius factors have Z norm at most `T+3Z`.
The value bound and seminorm bound come from the same third radius jets. -/
theorem avgRadius_second_zNorm {t₀ δ α T Z : ℝ} (hδ : 0 < δ)
    (hα : 1/2 < α) (hT : 0 ≤ T) (hZ : 0 ≤ Z)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ))
    (hr3 : ∀ i j k : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) i
      (pd (deltaJ t₀ δ) j (pd (deltaJ t₀ δ) k r)) p| ≤ T)
    (hrZ : zTop 3 α (deltaJ t₀ δ) r ≤ ENNReal.ofReal Z) :
    ∀ i j : Bool, zNorm α (deltaJ t₀ δ)
      (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (loc4R t₀ δ r))) ≤
      ENNReal.ofReal (T+3*Z) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  intro i j
  let a : ℕ := (if j then 1 else 0)+(if i then 1 else 0)
  let f := pd D i (pd D j (pd D true r))
  rw [zNorm_congr (avgRadius_second_formula hδ hr i j)]
  have hc : ContinuousOn f D :=
    (GC3.pd_contDiffOn hu (GC3.pd_contDiffOn hu (GC3.pd_contDiffOn hu hr true) j) i :
      ContDiffOn ℝ 0 f D).continuousOn
  have hs : zSemi α D f ≤ ENNReal.ofReal Z := (zSemi_third_le_zTop i j true).trans hrZ
  have hsfin : zSemi α D f < ⊤ := lt_of_le_of_lt hs ENNReal.ofReal_lt_top
  have hnorm : supNorm D (avgI a f) ≤ ENNReal.ofReal T :=
    supNorm_le_ofReal (fun _ hp => abs_avgI_le (rhoStar_deltaJ t₀ δ) a (hr3 i j true) hp)
  have hsemi : zSemi α D (avgI a f) ≤ 3*ENNReal.ofReal Z := by
    rw [CtxSmall3.avgI_eq_rhoAvg]
    have hz := (c3xZ3_rhoAvg t₀ δ α a hα (by positivity) f hc hsfin).2.2.2.1
    exact hz.trans (mul_le_mul' le_rfl hs)
  change supNorm D (avgI a f)+zSemi α D (avgI a f) ≤ _
  refine (add_le_add hnorm hsemi).trans_eq ?_
  rw [show (3:ENNReal) = ENNReal.ofReal (3:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hT (by positivity)]

end CriticalCollapse.Znorm186
