module

public import CriticalCollapse.Proofs.BnChainB.PrescribedJets
public import CriticalCollapse.Proofs.BnChainB.ConeDataJets
public import CriticalCollapse.Proofs.BnChainB.RetainedConeLapse

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set

/-- Graph node BNCD-TU (BNCD-CLOSE §3.6, Data). In the fixed common
coordinate the normalized outgoing trace is prescribed by the
background solution. Its actual within-domain derivatives through
order three have a compact-family bound. -/
theorem bncdTU_common_cone_jet_bounds
    {E : Set ℝ} {Λ : ℝ} {P : Set (ℝ × ℝ)} {D : ℝ → Set (ℝ × ℝ)}
    {v z X : ℝ → ℝ} {O R F : ℝ × ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hE : IsCompact E) (hP : IsCompact P)
    (hBg : IsDoubleNullSolution 3 Λ P O R F)
    (hRad : ∀ p ∈ P, 0 < partialV P R p)
    (hWidth : ∀ ε ∈ E, v ε ≤ z ε ∧ z ε < X ε)
    (hSol : ∀ ε ∈ E, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε))
    (hCone : ∀ ε ∈ E, ∀ x ∈ Icc (v ε) (X ε), (v ε,x) ∈ P ∩ D ε)
    (hTrace : ∀ ε ∈ E, ∀ x ∈ Icc (v ε) (X ε),
      r ε (v ε,x) = R (v ε,x) ∧ φ ε (v ε,x) = (1-ε)*F (v ε,x))
    (hVertex : ∀ ε ∈ E, O (v ε,v ε) = 1 ∧ Ω ε (v ε,v ε) = 1 ∧
      partialV P R (v ε,v ε) = 1/2) :
    ∃ C > 0, ∀ ε ∈ E, ∀ x ∈ Icc (z ε) (X ε), ∀ j : ℕ, j ≤ 3 →
      |((partialV (D ε))^[j] (r ε)) (v ε,x)|+
      |((partialV (D ε))^[j] (φ ε)) (v ε,x)|+
      |((partialV (D ε))^[j] (fun q => Real.log (Ω ε q))) (v ε,x)| ≤ C := by
  have hWide (ε : ℝ) (he : ε ∈ E) := (hWidth ε he).2
  have hUD (ε : ℝ) (he : ε ∈ E) := uniqueDiffOn_Icc (hWide ε he)
  have hSlice (ε : ℝ) (he : ε ∈ E) (x : ℝ) (hx : x ∈ Icc (z ε) (X ε)) :=
    hCone ε he x ⟨(hWidth ε he).1.trans hx.1,hx.2⟩
  have hId (ε : ℝ) (he : ε ∈ E) (x : ℝ) (hx : x ∈ Icc (z ε) (X ε)) :
      derivWithin id (Icc (z ε) (X ε)) x = 1 :=
    (hasDerivWithinAt_id x _).derivWithin (hUD ε he x hx)
  obtain ⟨C,hC,hPrescribed⟩ := bncdTU_prescribed_background_data
    (E := E) (K := 1) (S := P) (u := v) (l := z) (X := X)
    (t := fun ε => Icc (z ε) (X ε)) (x := fun _ => id)
    hE le_rfl hBg hP Subset.rfl hRad hWide hUD
    (fun ε he x hx => (hSlice ε he x hx).1)
    (fun _ _ => contDiffOn_id) (fun _ _ _ hx => hx)
    (fun ε he j hj _ x hx => by
      rw [iteratedDerivWithin_id (h := hUD ε he) hx,ite_eq_right (by omega : j ≠ 0)]
      split <;> norm_num)
    (fun ε he x hx => by rw [hId ε he x hx,inv_one])
  refine bncdTU_cone_jets_of_bound (E := E) (Λ := Λ) (u := v) (l := z) (X := X)
    (D := D) (Ω := Ω) (r := r) (φ := φ)
    (rd := fun ε x => R (v ε,x))
    (φd := fun ε x => (1-ε)*F (v ε,x))
    (ωd := fun ε x => ε*(2-ε)*Real.log 2 +
      (1-ε)^2*Real.log (O (v ε,x)/partialV P R (v ε,x)) +
      Real.log (partialV P R (v ε,x)))
    hWide hSol (fun ε he x hx => (hSlice ε he x hx).2) ?_ ⟨C,hC,?_⟩
  · intro ε he x hx
    have hx' : x ∈ Icc (v ε) (X ε) := ⟨(hWidth ε he).1.trans hx.1,hx.2⟩
    exact ⟨(hTrace ε he x hx').1,(hTrace ε he x hx').2,
      bncdTU_retained_cone_log_lapse ((hWidth ε he).1.trans_lt (hWide ε he))
        hBg (hSol ε he) (fun y hy => (hCone ε he y hy).1)
        (fun y hy => (hCone ε he y hy).2)
        (fun y hy => (hTrace ε he y hy).1) (fun y hy => (hTrace ε he y hy).2)
        (fun y hy => hRad _ (hCone ε he y hy).1) (hVertex ε he) x hx'⟩
  · intro ε he j hj x hx
    have hEq : EqOn
        (fun y => ε*(2-ε)*Real.log 2 +
          (1-ε)^2*Real.log (O (v ε,y)/partialV P R (v ε,y)) +
          Real.log (partialV P R (v ε,y)) +
          Real.log (derivWithin id (Icc (z ε) (X ε)) y))
        (fun y => ε*(2-ε)*Real.log 2 +
          (1-ε)^2*Real.log (O (v ε,y)/partialV P R (v ε,y)) +
          Real.log (partialV P R (v ε,y))) (Icc (z ε) (X ε)) := by
      intro y hy
      dsimp only
      rw [hId ε he y hy,Real.log_one,add_zero]
    have h := hPrescribed ε he j hj x hx
    simp only [id_eq] at h
    rwa [iteratedDerivWithin_congr hEq hx] at h

end CriticalCollapse.BnChainB
