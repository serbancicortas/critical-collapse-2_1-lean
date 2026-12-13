module

public import CriticalCollapse.Proofs.CtxHol2.GeometryLevelOne
public import CriticalCollapse.Proofs.CtxHol2.ScalarLevelOne

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b ZClass

/-- Graph node CTX-HOL: the complete
level-one source Holder size is bounded linearly by 1+E_1. The constant is
chosen only from r0,k before the exponent, Lambda, all rectangles, fields and
edge data. Only source domain C²/C³ regularity and low-order bounds are used. -/
theorem ctxHol_levelOne (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorHolder 1 α Q Ω2 r φ ≤ ENNReal.ofReal C*(1+edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cs,hCs,hS⟩ := ctxHol_scalar_levelOne r₀ k hr₀
  obtain ⟨Cp,hCp,hP⟩ := ctxHol_scalar_first_lower_exponent r₀ k hr₀
  obtain ⟨Cg,hCg,hG⟩ := ctxHol_geometry_levelOne_of_pairs r₀ k Cp hr₀ hCp.le
  let C := Cs+12*Cg
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let E := edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal C*(1+E)
    have hc : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    let β := α-1/2
    have hβ0 : 0 ≤ β := by dsimp [β]; linarith
    have hβ1 : β ≤ 1 := by dsimp [β]; linarith
    have hβα : β ≤ α := by dsimp [β]; linarith
    have he (A : ℝ) (hA : 0 ≤ A) : ENNReal.ofReal (A*(1+E.toReal)) = ENNReal.ofReal A*(1+E) := by
      rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_add (by norm_num) hE0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hfin]
    have hsp := hP Λ α β u₀ u₁ v₀ v₁ hu hv huLen hvLen hβ0 hβα hα1.le Ω2 r φ hsol hb
    change holderSemi β Q (partialU Q φ) ≤ ENNReal.ofReal Cp*(1+E) ∧
      holderSemi β Q (partialV Q φ) ≤ ENNReal.ofReal Cp*(1+E) at hsp
    rw [← he Cp hCp.le] at hsp
    have hpu := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cp*(1+E.toReal)) hsp.1
    have hpv := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cp*(1+E.toReal)) hsp.2
    have hωC := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
    have heOU : holderSemi1 β (Icc u₀ u₁)
        (iteratedDerivWithin 1 (fun u => Real.log (Ω2 (u,v₀))) (Icc u₀ u₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    have heOV : holderSemi1 β (Icc v₀ v₁)
        (iteratedDerivWithin 1 (fun v => Real.log (Ω2 (u₀,v))) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans le_self_add)
    have heRU : holderSemi1 β (Icc u₀ u₁)
        (iteratedDerivWithin 2 (fun u => r (u,v₀)) (Icc u₀ u₁)) ≤ E := le_add_self.trans le_self_add
    have heRV : holderSemi1 β (Icc v₀ v₁)
        (iteratedDerivWithin 2 (fun v => r (u₀,v)) (Icc v₀ v₁)) ≤ E := le_add_self
    have heO := ctxHol_edge_holder_pairs hu hv 1 (hωC.of_le (by norm_num)) hfin heOU heOV
    have heR := ctxHol_edge_holder_pairs hu hv 2 (hsol.2.2.2.1.of_le (by norm_num)) hfin heRU heRV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at heO heR
    have hg := hG Λ β u₀ u₁ v₀ v₁ hu hv huLen hvLen hβ0 hβ1 Ω2 r φ hsol hb E.toReal hE0
      (fun p hp q hq => ⟨hpu p hp q hq,hpv p hp q hq⟩) heO.1 heO.2 heR.1 heR.2
    have hou := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cg*(1+E.toReal)) hg.1
    have hov := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cg*(1+E.toReal)) hg.2.1
    have howords : ∀ d : Fin 1 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) (fun p => Real.log (Ω2 p))) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) (fun p => Real.log (Ω2 p))) q| ≤
          Cg*(1+E.toReal)*zDist p q^β := by
      intro d p hp q hq
      cases hd : d 0
      · simpa [Q,List.ofFn_succ,pd,hd] using hov p hp q hq
      · simpa [Q,List.ofFn_succ,pd,hd] using hou p hp q hq
    have ho := ctxHol_holderSize_of_null_pairs hsol.2.1 1 (hωC.of_le (by norm_num))
      (by positivity : 0 ≤ Cg*(1+E.toReal)) hβ0 hβ1 howords
    have hr := ctxHol_holderSize_of_null_pairs hsol.2.1 2 (hsol.2.2.2.1.of_le (by norm_num))
      (by positivity : 0 ≤ Cg*(1+E.toReal)) hβ0 hβ1 hg.2.2
    have hφ := hS Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen (by linarith : 0 ≤ α) hα1.le Ω2 r φ hsol hb
    change c3xHolderDerivativeSize 1 α (rhoTDomain Q) (pullbackRhoT φ) ≤ ENNReal.ofReal Cs*(1+E) at hφ
    rw [← he Cs hCs.le] at hφ
    norm_num only [Nat.reduceAdd,pow_succ,pow_zero,one_mul] at ho hr
    have hh := add_le_add (add_le_add hφ ho) hr
    change interiorHolder 1 α Q Ω2 r φ ≤ _ at hh
    have hs : ENNReal.ofReal (Cs*(1+E.toReal))+ENNReal.ofReal (4*(Cg*(1+E.toReal)))+
        ENNReal.ofReal (8*(Cg*(1+E.toReal))) = ENNReal.ofReal (C*(1+E.toReal)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [C]
      ring
    rw [hs,he C hC.le] at hh
    exact hh

end CriticalCollapse.CtxHol
