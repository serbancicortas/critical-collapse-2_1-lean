module

public import CriticalCollapse.Proofs.CextO2.HolderBridge

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO CtxHol Loc4b ZClass
open scoped ENNReal

/-- Graph node CTX-STRIP (675,716): each canonical
second derivative is one of HOL's ordered coordinate words. -/
theorem secondPartial_is_word (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (i : Fin 3) :
    ∃ d : Fin 2 → Bool, secondPartials S f i =
      (List.ofFn d).foldr (fun b g => pd S b g) f := by
  fin_cases i
  · exact ⟨![true,true], by simp [List.ofFn_succ,pd,secondPartials]⟩
  · exact ⟨![true,false], by simp [List.ofFn_succ,pd,secondPartials]⟩
  · exact ⟨![false,false], by simp [List.ofFn_succ,pd,secondPartials]⟩

/-- Graph node CTX-STRIP (675,716): each canonical
third radius derivative is one of HOL's ordered coordinate words. -/
theorem thirdPartial_is_word (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (i : Fin 4) :
    ∃ d : Fin 3 → Bool, thirdPartials S f i =
      (List.ofFn d).foldr (fun b g => pd S b g) f := by
  fin_cases i
  · exact ⟨![true,true,true], by simp [List.ofFn_succ,pd,thirdPartials]⟩
  · exact ⟨![true,true,false], by simp [List.ofFn_succ,pd,thirdPartials]⟩
  · exact ⟨![true,false,false], by simp [List.ofFn_succ,pd,thirdPartials]⟩
  · exact ⟨![false,false,false], by simp [List.ofFn_succ,pd,thirdPartials]⟩

/-- Graph node CTX-STRIP (721): HOL's unweighted
alpha and beta bounds control exactly the weighted topTwo used by CEXT-O.
The scalar beta loss and its rho weight are handled explicitly; no top-order
finiteness or global differentiability is assumed. -/
theorem topTwo_le_hol {Q : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {α d w : ℝ}
    (hd : ∀ x ∈ rhoTDomain Q, ∀ y ∈ rhoTDomain Q, zDist x y ≤ d)
    (hw : ∀ x ∈ rhoTDomain Q, x.1 ≤ w) :
    topTwo α (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p)))
        (pullbackRhoT r) (pullbackRhoT φ) ≤
      interiorTwoSup Q Ω r φ + ENNReal.ofReal (1+Real.sqrt d+Real.sqrt w)*
        interiorHolder 2 α Q Ω r φ := by
  let A := ENNReal.ofReal (1+Real.sqrt d+Real.sqrt w)
  let Hφ := c3xHolderDerivativeSize 2 α (rhoTDomain Q) (pullbackRhoT φ)
  let Hω := c3xHolderDerivativeSize 2 (α-1/2) (rhoTDomain Q)
    (pullbackRhoT (fun p => Real.log (Ω p)))
  let Hr := c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain Q) (pullbackRhoT r)
  have hA : 1 ≤ A := by
    change (1:ℝ≥0∞) ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg d, Real.sqrt_nonneg w])
  have hφ : (⨆ i : Fin 3, zSemi α (rhoTDomain Q)
      (secondPartials (rhoTDomain Q) (pullbackRhoT φ) i)) ≤ A*Hφ := by
    apply iSup_le
    intro i
    obtain ⟨e,he⟩ := secondPartial_is_word (rhoTDomain Q) (pullbackRhoT φ) i
    have hh : holderSemi α (rhoTDomain Q) (secondPartials (rhoTDomain Q) (pullbackRhoT φ) i) ≤ Hφ := by
      rw [he]
      change _ ≤ ⨆ e : Fin 2 → Bool, holderSemi α (rhoTDomain Q)
        ((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT φ))
      exact le_iSup (fun e : Fin 2 → Bool => holderSemi α (rhoTDomain Q)
        ((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT φ))) e
    exact (zSemi_le_holderSemi (f := secondPartials (rhoTDomain Q) (pullbackRhoT φ) i) hd hw).trans
      (show A * holderSemi α (rhoTDomain Q) (secondPartials (rhoTDomain Q) (pullbackRhoT φ) i) ≤ A*Hφ from by gcongr)
  have hω : (⨆ i : Fin 3, holderSemi (α-1/2) (rhoTDomain Q)
      (secondPartials (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p))) i)) ≤ Hω := by
    apply iSup_le
    intro i
    obtain ⟨e,he⟩ := secondPartial_is_word (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p))) i
    rw [he]
    exact le_iSup (fun e : Fin 2 → Bool => holderSemi (α-1/2) (rhoTDomain Q)
      ((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (pullbackRhoT (fun p => Real.log (Ω p))))) e
  have hr : (⨆ i : Fin 4, holderSemi (α-1/2) (rhoTDomain Q)
      (thirdPartials (rhoTDomain Q) (pullbackRhoT r) i)) ≤ Hr := by
    apply iSup_le
    intro i
    obtain ⟨e,he⟩ := thirdPartial_is_word (rhoTDomain Q) (pullbackRhoT r) i
    rw [he]
    exact le_iSup (fun e : Fin 3 → Bool => holderSemi (α-1/2) (rhoTDomain Q)
      ((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT r))) e
  have hωA : Hω ≤ A*Hω := by
    calc Hω = 1*Hω := by simp
         _ ≤ A*Hω := by gcongr
  have hrA : Hr ≤ A*Hr := by
    calc Hr = 1*Hr := by simp
         _ ≤ A*Hr := by gcongr
  have hh := add_le_add (add_le_add (add_le_add (topTwo_sup_le_interiorTwoSup (Q := Q) (Ω := Ω) (r := r) (φ := φ)) hφ)
    (hω.trans hωA)) (hr.trans hrA)
  unfold topTwo
  change _ ≤ interiorTwoSup Q Ω r φ + A*(Hφ+Hω+Hr)
  calc _ ≤ interiorTwoSup Q Ω r φ + A*Hφ + A*Hω + A*Hr := hh
    _ = _ := by simp only [mul_add,add_assoc]

end CriticalCollapse.CextO2
