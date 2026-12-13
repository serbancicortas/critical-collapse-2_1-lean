module

public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.Model2.BNC03

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set

/-- Graph node BNC-05#extension: bounds
on the four scalar entries bound the norm of the actual bilinear
second derivative in the product norm. -/
theorem bnc05_matrix_norm_le {δ : ℝ} (hδ : 0 ≤ δ)
    (B : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))
    (h11 : |B (1,0) (1,0)| ≤ δ) (h12 : |B (1,0) (0,1)| ≤ δ)
    (h21 : |B (0,1) (1,0)| ≤ δ) (h22 : |B (0,1) (0,1)| ≤ δ) : ‖B‖ ≤ 4*δ := by
  apply B.opNorm_le_bound (by positivity)
  intro v
  apply (B v).opNorm_le_bound (by positivity)
  intro w
  have hv : v=v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1) := by ext <;> simp
  have hw : w=w.1 • ((1:ℝ),0)+w.2 • ((0:ℝ),1) := by ext <;> simp
  have he : B v w = v.1*w.1*B (1,0) (1,0)+v.1*w.2*B (1,0) (0,1)+
      (v.2*w.1*B (0,1) (1,0)+v.2*w.2*B (0,1) (0,1)) := by
    conv_lhs => rw [hv,hw]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  have hv1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  have hw1 : |w.1| ≤ ‖w‖ := norm_fst_le w
  have hw2 : |w.2| ≤ ‖w‖ := norm_snd_le w
  have hterm (v w e : ℝ) (he : |e| ≤ δ) : |v*w*e| ≤ |v| *|w| *δ := by
    simpa only [abs_mul] using mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg v) (abs_nonneg w))
  rw [Real.norm_eq_abs,he]
  calc
    _ ≤ |v.1| *|w.1| *δ+|v.1| *|w.2| *δ+(|v.2| *|w.1| *δ+|v.2| *|w.2| *δ) :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hterm _ _ _ h11) (hterm _ _ _ h12)))
        ((abs_add_le _ _).trans (add_le_add (hterm _ _ _ h21) (hterm _ _ _ h22))))
    _ ≤ ‖v‖*‖w‖*δ+‖v‖*‖w‖*δ+(‖v‖*‖w‖*δ+‖v‖*‖w‖*δ) := by gcongr
    _ = (4*δ*‖v‖)*‖w‖ := by ring

/-- Graph node BNC-05#extension: the
coordinate C2,1 bound gives uniform continuity of the function and
both ACTUAL Frechet jets. The second Frechet derivative is Lipschitz
with constant 4L; no tensor-continuity premise is assumed. -/
theorem bnc05_frechet_jets_lipschitz {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f S) {L : NNReal}
    (hLip : LipschitzOnWith L (bnc05Jet S f) S) :
    UniformContinuousOn f S ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 → UniformContinuousOn (iteratedFDerivWithin ℝ k f S) S) ∧
      LipschitzOnWith (4*L) (iteratedFDerivWithin ℝ 2 f S) S := by
  have hcomp (p : ℝ × ℝ) (hp : p ∈ S) (q : ℝ × ℝ) (hq : q ∈ S) (j : Fin 7) :
      |bnc05Jet S f p j-bnc05Jet S f q j| ≤ L*dist p q := by
    have hh := norm_le_pi_norm (bnc05Jet S f p-bnc05Jet S f q) j
    simpa only [Real.norm_eq_abs,Pi.sub_apply,dist_eq_norm] using
      hh.trans (hLip.dist_le_mul p hp q hq)
  have h0 : LipschitzOnWith L f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    simpa [bnc05Jet,Real.dist_eq] using hcomp p hp q hq 0
  have h1 : LipschitzOnWith (2*L) (iteratedFDerivWithin ℝ 1 f S) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [dist_iteratedFDerivWithin_one f f (hS p hp) (hS q hq),dist_eq_norm,
      ← CextO.derivativeFromPartials_eq,← CextO.derivativeFromPartials_eq,
      GtCt14.derivativeFromPartials_sub]
    have hh := CextO.norm_derivativeFromPartials_le (by positivity : 0 ≤ (L:ℝ)*dist p q)
      (by simpa [bnc05Jet] using hcomp p hp q hq 1)
      (by simpa [bnc05Jet] using hcomp p hp q hq 2)
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc] using hh
  have h2 : LipschitzOnWith (4*L) (iteratedFDerivWithin ℝ 2 f S) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    let B := fderivWithin ℝ (fderivWithin ℝ f S) S p-fderivWithin ℝ (fderivWithin ℝ f S) S q
    have hentry (v w : ℝ × ℝ) : B v w =
        fderivWithin ℝ (fun z => fderivWithin ℝ f S z w) S p v-
          fderivWithin ℝ (fun z => fderivWithin ℝ f S z w) S q v := by
      rw [Model2.fderivWithin_entry hf hS hp v w,Model2.fderivWithin_entry hf hS hq v w]
      rfl
    have hB : ‖B‖ ≤ 4*((L:ℝ)*dist p q) := by
      apply bnc05_matrix_norm_le (by positivity)
      · rw [hentry]
        change |partialU S (partialU S f) p-partialU S (partialU S f) q| ≤ _
        simpa [bnc05Jet] using hcomp p hp q hq 3
      · rw [hentry]
        change |partialU S (partialV S f) p-partialU S (partialV S f) q| ≤ _
        simpa [bnc05Jet] using hcomp p hp q hq 5
      · rw [hentry]
        change |partialV S (partialU S f) p-partialV S (partialU S f) q| ≤ _
        simpa [bnc05Jet] using hcomp p hp q hq 4
      · rw [hentry]
        change |partialV S (partialV S f) p-partialV S (partialV S f) q| ≤ _
        simpa [bnc05Jet] using hcomp p hp q hq 6
    rw [dist_eq_norm]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    have he : (iteratedFDerivWithin ℝ 2 f S p-iteratedFDerivWithin ℝ 2 f S q) v = B (v 0) (v 1) := by
      simp only [sub_apply,iteratedFDerivWithin_two_apply f hS hp v,
        iteratedFDerivWithin_two_apply f hS hq v]
      rfl
    rw [he,Fin.prod_univ_two]
    calc
      _ ≤ ‖B‖*‖v 0‖*‖v 1‖ := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (4*((L:ℝ)*dist p q))*‖v 0‖*‖v 1‖ := by gcongr
      _ = _ := by simp only [NNReal.coe_mul,NNReal.coe_ofNat]; ring
  refine ⟨h0.uniformContinuousOn,?_,h2⟩
  intro k hk1 hk2
  rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
  · exact h1.uniformContinuousOn
  · exact h2.uniformContinuousOn

end CriticalCollapse.BnChainD
