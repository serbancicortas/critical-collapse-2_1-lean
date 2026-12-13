module

public import CriticalCollapse.Proofs.B0ChainA.CurvePasting
public import CriticalCollapse.Proofs.B0in286.B0In31

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 Elem

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.393): the numerical
P1 threshold implies the geometric gap on every source ray. -/
theorem glue_curve_gap {n : ℕ} {Λ uIn : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1) :
    ∀ u ∈ Ico uIn 0, u < b0vC n Λ u := by
  intro u hu
  have habs : |u| ≤ |uIn| := by
    rw [abs_of_neg hu.2,abs_of_neg huIn]
    linarith only [hu.1]
  have hs : b0K n Λ * |u| ^ (b0c n ^ 2 + 1) < 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity))
      (b0K_pos n hΛ).le).trans_lt hP1
  have hm := mul_lt_mul_of_pos_right hs (abs_pos.mpr hu.2.ne)
  have hp : |u| ^ (b0c n ^ 2 + 1) * |u| = |u| ^ (b0c n ^ 2 + 2) := by
    rw [← Real.rpow_add_one (abs_pos.mpr hu.2.ne).ne']
    congr 1
    ring
  rw [mul_assoc,hp,one_mul] at hm
  dsimp only [b0vC]
  rw [abs_of_neg hu.2]
  rw [abs_of_neg hu.2] at hm
  linarith

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.393-398), complete
physical source-data realization: construct one smooth solution of ALL FIVE
frozen equations on D from the two smooth source solutions, C1 matching and
source radius positivity. The centre data and mass normalization are retained
for the SAME fields. Neither higher-jet matching, solved wave identities,
collar geometry nor a nonzero centre radius is an extra premise. The remaining
node-level task is instantiation from the entire IN31/IN41 producer contracts. -/
theorem glue_physical_solution {n : ℕ} {Λ uIn : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    {Ω1 r1 φ1 Ω2 r2 φ2 : ℝ × ℝ → ℝ}
    (hs1 : ∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (B0.regionI n Λ uIn) Ω1 r1 φ1)
    (hs2 : ∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (B0.regionII n Λ uIn) Ω2 r2 φ2)
    (hcentre : HasCenterData (B0.regionI n Λ uIn) (phiCenterLog (b0c n)) Ω1 r1 φ1)
    (hr2 : ∀ p ∈ B0.regionII n Λ uIn, 0 < r2 p)
    (hmatch :
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φ1,fun p => Real.log (Ω1 p),r1]
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φ2,fun p => Real.log (Ω2 p),r2]
      ∀ i, ∀ u ∈ Ico uIn 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU (B0.regionI n Λ uIn) (X1 i) (u,b0vC n Λ u) =
          partialU (B0.regionII n Λ uIn) (X2 i) (u,b0vC n Λ u) ∧
        partialV (B0.regionI n Λ uIn) (X1 i) (u,b0vC n Λ u) =
          partialV (B0.regionII n Λ uIn) (X2 i) (u,b0vC n Λ u)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω Ω1 (B0.regionI n Λ uIn) ∧ EqOn r r1 (B0.regionI n Λ uIn) ∧
        EqOn φ φ1 (B0.regionI n Λ uIn)) ∧
      (EqOn Ω Ω2 (B0.regionII n Λ uIn) ∧ EqOn r r2 (B0.regionII n Λ uIn) ∧
        EqOn φ φ2 (B0.regionII n Λ uIn)) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn) Ω r φ) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ ∧
      ∀ u ∈ Ico uIn 0,
        r (u,u) = 0 ∧ partialU (b0D uIn) r (u,u) = -(1/2) ∧
        hawkingMass Λ (b0D uIn) Ω r (u,u) = 0 := by
  let RI := B0.regionI n Λ uIn
  let RII := B0.regionII n Λ uIn
  let A := RI ∩ {p | p.1 < p.2}
  let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φ1,fun p => Real.log (Ω1 p),r1]
  let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φ2,fun p => Real.log (Ω2 p),r2]
  obtain ⟨hd1,hd2,hdA⟩ := glue_physical_domains hΛ huIn hP1
  have hgap := glue_curve_gap hΛ huIn hP1
  have hUnion : RI ∪ RII = b0D uIn := regionI_union_regionII hΛ hgap
  have hX1 : ∀ i, Reg41Smooth RI (X1 i) := by
    intro i k
    have hh := hs1 (max 3 k) (by omega)
    fin_cases i
    · exact hh.2.2.2.2.1.of_le (by exact_mod_cast (le_max_right 3 k))
    · exact (hh.2.2.1.of_le (by exact_mod_cast (le_max_right 3 k))).log
        (fun p hp => (hh.2.2.2.2.2.1 p hp).ne')
    · exact hh.2.2.2.1.of_le (by exact_mod_cast (show k ≤ max 3 k + 1 by omega))
  have hX2 : ∀ i, Reg41Smooth RII (X2 i) := by
    intro i k
    have hh := hs2 (max 3 k) (by omega)
    fin_cases i
    · exact hh.2.2.2.2.1.of_le (by exact_mod_cast (le_max_right 3 k))
    · exact (hh.2.2.1.of_le (by exact_mod_cast (le_max_right 3 k))).log
        (fun p hp => (hh.2.2.2.2.2.1 p hp).ne')
    · exact hh.2.2.2.1.of_le (by exact_mod_cast (show k ≤ max 3 k + 1 by omega))
  have hr1 : ∀ p ∈ RI, p.1 < p.2 → r1 p ≠ 0 := by
    intro p hp hoff hz
    exact hoff.ne ((hcentre.1 p hp).2.mp hz)
  have hsA := Model2.isDoubleNullSolution_mono (hs1 3 (by norm_num)) inter_subset_left hdA.unique
  obtain ⟨_,X,hX,hSmooth⟩ := glue_physical_fields hΛ huIn hP1 hgap hX1 hX2 hr1
    (fun p hp => (hr2 p hp).ne') hmatch
    (glue_solved_waves hsA (fun p hp => hr1 p hp.1 hp.2))
    (glue_solved_waves (hs2 3 (by norm_num)) (fun p hp => (hr2 p hp).ne'))
  let Ω : ℝ × ℝ → ℝ := fun p => Real.exp (X 1 p)
  let r := X 2
  let φ := X 0
  have he1 : EqOn Ω Ω1 RI ∧ EqOn r r1 RI ∧ EqOn φ φ1 RI := by
    refine ⟨?_,(hX 2).1,(hX 0).1⟩
    intro p hp
    dsimp only [Ω]
    rw [(hX 1).1 hp]
    exact Real.exp_log ((hs1 3 (by norm_num)).2.2.2.2.2.1 p hp)
  have he2 : EqOn Ω Ω2 RII ∧ EqOn r r2 RII ∧ EqOn φ φ2 RII := by
    refine ⟨?_,(hX 2).2,(hX 0).2⟩
    intro p hp
    dsimp only [Ω]
    rw [(hX 1).2 hp]
    exact Real.exp_log ((hs2 3 (by norm_num)).2.2.2.2.2.1 p hp)
  have hsD : IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ := by
    rw [← hUnion]
    exact glue_solution_of_field_agreement (hs1 3 (by norm_num)) (hs2 3 (by norm_num))
      he1 he2 (by rw [hUnion]; exact (hSmooth 1 3).exp)
      (by rw [hUnion]; exact hSmooth 2 4) (by rw [hUnion]; exact hSmooth 0 3)
  have hRI : RI ⊆ b0D uIn := by rw [← hUnion]; exact subset_union_left
  have eU {f f1 : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (b0D uIn))
      (he : EqOn f f1 RI) : EqOn (partialU (b0D uIn) f) (partialU RI f1) RI := by
    intro p hp
    exact (Model2.partialU_subset hRI hd1.unique hp
      (hf.differentiableOn one_ne_zero p (hRI hp))).symm.trans (DoubleNull.partialU_congr he hp)
  have eV {f f1 : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (b0D uIn))
      (he : EqOn f f1 RI) : EqOn (partialV (b0D uIn) f) (partialV RI f1) RI := by
    intro p hp
    exact (Model2.partialV_subset hRI hd1.unique hp
      (hf.differentiableOn one_ne_zero p (hRI hp))).symm.trans (DoubleNull.partialV_congr he hp)
  have hrD : ContDiffOn ℝ 1 r (b0D uIn) := hSmooth 2 1
  have hpD : ContDiffOn ℝ 1 φ (b0D uIn) := hSmooth 0 1
  have hOD : ContDiffOn ℝ 1 Ω (b0D uIn) := (hSmooth 1 1).exp
  have centreRI {p : ℝ × ℝ} (hp : p ∈ b0D uIn) (he : p.1 = p.2) : p ∈ RI := by
    exact ⟨hp.1,hp.2.1.trans_lt hp.2.2,hp.2.1,
      he ▸ (hgap p.1 ⟨hp.1,hp.2.1.trans_lt hp.2.2⟩).le⟩
  refine ⟨Ω,r,φ,he1,he2,?_,?_,?_⟩
  · intro k hk
    exact ⟨hk,hsD.2.1,(hSmooth 1 k).exp,hSmooth 2 (k+1),hSmooth 0 k,hsD.2.2.2.2.2⟩
  · constructor
    · intro p hp
      have hp' := hp
      rw [← hUnion] at hp'
      rcases hp' with hp' | hp'
      · rw [he1.2.1 hp']
        exact hcentre.1 p hp'
      · have hpos : 0 < r p := by rw [he2.2.1 hp']; exact hr2 p hp'
        have hoff : p.1 < p.2 := (hgap p.1 ⟨hp'.1,hp'.2.1⟩).trans_le hp'.2.2.1
        exact ⟨hpos.le,⟨fun h => False.elim (hpos.ne' h),fun h => False.elim (hoff.ne h)⟩⟩
    · intro p hp he
      have hpI := centreRI hp he
      have hc := hcentre.2 p hpI he
      rw [eV hrD he1.2.1 hpI,he1.2.2 hpI,eU hpD he1.2.2 hpI,eV hpD he1.2.2 hpI,
        he1.1 hpI,eU hOD he1.1 hpI,eV hOD he1.1 hpI]
      exact hc
  · intro u hu
    have hpI : (u,u) ∈ RI := ⟨hu.1,hu.2,le_rfl,(hgap u hu).le⟩
    have hpD : (u,u) ∈ b0D uIn := ⟨hu.1,le_rfl,hu.2⟩
    have hc := hcentre.2 (u,u) hpI rfl
    have hr0 : r (u,u) = 0 := (he1.2.1 hpI).trans ((hcentre.1 (u,u) hpI).2.mpr rfl)
    have hRIK : RI = Ri211.regionK (b0c n ^ 2) (b0K n Λ) uIn := by
      ext p
      simp only [RI,B0.regionI,Ri211.regionK,b0vC]
      ring_nf
    have huR : partialU RI r1 (u,u) = -(1/2) := by
      have h1 := hs1 2 le_rfl
      have hc1 := hcentre
      change IsDoubleNullSolution 2 Λ RI Ω1 r1 φ1 at h1
      change HasCenterData RI (phiCenterLog (b0c n)) Ω1 r1 φ1 at hc1
      rw [hRIK] at h1 hc1 hpI ⊢
      exact (B0in286.b0In31_centerGauge (sq_nonneg _) (b0K_pos n hΛ) huIn hP1
        h1 hc1 (u,u) hpI rfl).1
    have huR' : partialU (b0D uIn) r (u,u) = -(1/2) := (eU hrD he1.2.1 hpI).trans huR
    refine ⟨hr0,huR',?_⟩
    unfold hawkingMass
    rw [hr0,huR',eV hrD he1.2.1 hpI,hc.1,he1.1 hpI,hc.2.2.2.2.1]
    norm_num

end CriticalCollapse.B0ChainA
