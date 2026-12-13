module

public import CriticalCollapse.Proofs.CextO2.TopBridge
public import CriticalCollapse.Proofs.CextO2.Monotonicity
public import CriticalCollapse.Proofs.GC3.C3xGC3
public import CriticalCollapse.Proofs.C3Ab3Full.FieldBridge

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 ZClass Loc4b DoubleNull
open scoped ENNReal

/-- Graph node CTX-GC(d), source top₂ carrier bridge: the three canonical scalar second partials control
all four ordered words. Within-domain mixed-partial symmetry discharges
the missing order at every boundary point. -/
theorem topTwo_scalar_weightedSize_le {D : Set (ℝ × ℝ)} {α : ℝ}
    {ω r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hacc : D ⊆ closure (interior D)) (hφ : ContDiffOn ℝ 2 φ D) :
    c3xWeightedDerivativeSize 2 α D φ ≤ topTwo α D ω r φ := by
  have hcomp (i : Fin 3) : zSemi α D (secondPartials D φ i) ≤ topTwo α D ω r φ :=
    (le_iSup (fun j : Fin 3 => zSemi α D (secondPartials D φ j)) i).trans
      (le_add_self.trans (le_self_add.trans le_self_add))
  apply iSup_le
  intro d
  cases h0 : d 0 <;> cases h1 : d 1
  · simpa [List.ofFn_succ,pd,h0,h1,secondPartials] using hcomp 2
  · have he : EqOn ((List.ofFn d).foldr (fun b g => pd D b g) φ)
        (secondPartials D φ 1) D := by
      intro p hp
      simpa [List.ofFn_succ,pd,h0,h1,secondPartials] using
        (partialU_partialV_comm hφ hD hp (hacc hp)).symm
    rw [C3Ab3Full.zSemi_congr he]
    exact hcomp 1
  · simpa [List.ofFn_succ,pd,h0,h1,secondPartials] using hcomp 1
  · simpa [List.ofFn_succ,pd,h0,h1,secondPartials] using hcomp 0

/-- Graph node CTX-GC(d): canonical
second partial β bounds control all ordered second partials. -/
theorem canonicalTwo_holderSize_le {D : Set (ℝ × ℝ)} {β : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hacc : D ⊆ closure (interior D)) (hf : ContDiffOn ℝ 2 f D) :
    c3xHolderDerivativeSize 2 β D f ≤ ⨆ i : Fin 3, holderSemi β D (secondPartials D f i) := by
  have hcomp (i : Fin 3) : holderSemi β D (secondPartials D f i) ≤
      ⨆ j : Fin 3, holderSemi β D (secondPartials D f j) :=
    le_iSup (fun j : Fin 3 => holderSemi β D (secondPartials D f j)) i
  apply iSup_le
  intro d
  cases h0 : d 0 <;> cases h1 : d 1
  · simp [List.ofFn_succ,pd,h0,h1,secondPartials]
  · have he : EqOn ((List.ofFn d).foldr (fun b g => pd D b g) f)
        (secondPartials D f 1) D := by
      intro p hp
      simpa [List.ofFn_succ,pd,h0,h1,secondPartials] using
        (partialU_partialV_comm hf hD hp (hacc hp)).symm
    exact (holderSemi_mono_congr (Subset.refl _) he β).trans (hcomp 1)
  · simp [List.ofFn_succ,pd,h0,h1,secondPartials]
  · simp [List.ofFn_succ,pd,h0,h1,secondPartials]

/-- Graph node CTX-GC(d): canonical
third radius β bounds control all eight ordered third partials, by the
two within-domain commutations at the available C³ order. -/
theorem canonicalThree_holderSize_le {D : Set (ℝ × ℝ)} {β : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hacc : D ⊆ closure (interior D)) (hf : ContDiffOn ℝ 3 f D) :
    c3xHolderDerivativeSize 3 β D f ≤ ⨆ i : Fin 4, holderSemi β D (thirdPartials D f i) := by
  let B := ⨆ i : Fin 4, holderSemi β D (thirdPartials D f i)
  have hcomp (i : Fin 4) : holderSemi β D (thirdPartials D f i) ≤ B :=
    le_iSup (fun j : Fin 4 => holderSemi β D (thirdPartials D f j)) i
  have he : EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) D :=
    fun p hp => (partialU_partialV_comm (hf.of_le (by norm_num)) hD hp (hacc hp)).symm
  have hPU : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU (n := 2) hf hD
  have hPV : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV (n := 2) hf hD
  have hU (i : Fin 3) : holderSemi β D (secondPartials D (partialU D f) i) ≤ B := by
    fin_cases i
    · exact hcomp 0
    · exact (holderSemi_mono_congr (Subset.refl _) (fun p hp => DoubleNull.partialU_congr he hp) β).trans (hcomp 1)
    · have he' : EqOn (secondPartials D (partialU D f) 2) (thirdPartials D f 2) D := by
        intro p hp
        change partialV D (partialV D (partialU D f)) p = partialU D (partialV D (partialV D f)) p
        rw [DoubleNull.partialV_congr he hp]
        exact (partialU_partialV_comm hPV hD hp (hacc hp)).symm
      exact (holderSemi_mono_congr (Subset.refl _) he' β).trans (hcomp 2)
  have hV (i : Fin 3) : holderSemi β D (secondPartials D (partialV D f) i) ≤ B := by
    fin_cases i
    · exact hcomp 1
    · exact hcomp 2
    · exact hcomp 3
  have hUb : c3xHolderDerivativeSize 2 β D (partialU D f) ≤ B :=
    (canonicalTwo_holderSize_le hD hacc hPU).trans (iSup_le hU)
  have hVb : c3xHolderDerivativeSize 2 β D (partialV D f) ≤ B :=
    (canonicalTwo_holderSize_le hD hacc hPV).trans (iSup_le hV)
  apply iSup_le
  intro d
  rw [GC3.foldr_ofFn_succ]
  cases hd : d (Fin.last 2)
  · exact (le_iSup (fun w : Fin 2 → Bool => holderSemi β D
      ((List.ofFn w).foldr (fun b g => pd D b g) (partialV D f))) (Fin.init d)).trans hVb
  · exact (le_iSup (fun w : Fin 2 → Bool => holderSemi β D
      ((List.ofFn w).foldr (fun b g => pd D b g) (partialU D f))) (Fin.init d)).trans hUb

end CriticalCollapse.Cext206
