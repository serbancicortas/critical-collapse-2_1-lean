module

public import CriticalCollapse.Proofs.BnChainC.CanonicalInteriorTransfer
public import CriticalCollapse.Proofs.GGGou2.FormalRelations
public import CriticalCollapse.Proofs.GtCore148.HigherAlgebra

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Bnc181 BnChainC Elem Geom GGGou2

/-- Graph node BNC09-07. Transfer the complete one-sided
condition (D) through the actual six-piece cover and add the pure incoming
rows from the complete order-two transport conclusion. The ambient second
jets and the two pure outgoing third scalar and log-lapse rows share one
bound wherever the clearance in (D) holds. -/
theorem bnc0907_bulk_rows_of_bncD_steps13
    {n : ℕ} (hn : 4 ≤ n) {Λ a vStar εa εb : ℝ} {X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {H5 H6 : Prop}
    (hΛ : Λ < 0) (hvStar : vStar < 0) (hJ : Icc εa εb ⊆ Ioo 0 1)
    (ha : ∀ ε ∈ Icc εa εb, a < uEps ε) (hX : ∀ ε ∈ Icc εa εb, uEps ε < X ε) :
    let J := Icc εa εb
    let D := fun ε => bnc04Domain a (uEps ε) (X ε)
    let S := fun i ε => bncdClosedPiece n Λ a vStar ε (X ε) i
    let ω := fun ε p => Real.log (Ω ε p)
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∃ δ > 0,
      (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, i.val < 4 → ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        ∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (δ ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
      (H5 → H6 → ∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        (∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (δ ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
        (4 ≤ i.val → |((partialV (S i ε))^[3] (ω ε)) p| ≤ K))) ∧
      AntitoneOn (fun U : ℝ => U^(-20 : ℝ)) (Ioi 0) ∧
      (∀ ε ∈ J, |uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
        ∀ U, |uEps ε| ≤ U → U⁻¹ ≤ (2 : ℝ)^(1/εa) ∧
          U^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa))) →
    (∃ B > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      |partialU (D ε) (partialU (D ε) (r ε)) p| ≤ B ∧
      |partialU (D ε) (partialU (D ε) (partialU (D ε) (r ε))) p| ≤ B ∧
      |partialU (D ε) (partialU (D ε) (φ ε)) p| ≤ B ∧
      |partialU (D ε) (partialU (D ε) (ω ε)) p| ≤ B) →
    H5 → H6 →
    ∃ δ > 0, ∃ C > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧
      (δ < p.2-p.1 →
        (∀ f ∈ [r ε,φ ε,ω ε], ∀ w : List Bool, w.length ≤ 2 →
          |wordPartial (D ε) w f p| ≤ C) ∧
        |wordPartial (D ε) [false,false,false] (φ ε) p| ≤ C ∧
        |wordPartial (D ε) [false,false,false] (ω ε) p| ≤ C) := by
  intro J D S ω hs hBncD hBnc08Steps13 h5 h6
  obtain ⟨⟨δ,hδ,_,hD⟩,_,_⟩ := hBncD
  obtain ⟨K,hK,hpiece⟩ := hD h5 h6
  obtain ⟨B,hB,hpure⟩ := hBnc08Steps13
  have hOn (ε : ℝ) (hε : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      ∃ i, p ∈ S i ε := by
    have hcover := (bncdThm_canonical_pieces (a := a) (X := X ε)
      hn hΛ hvStar (hJ hε)).2.1
    exact mem_iUnion.mp (hcover.symm ▸ hp)
  obtain ⟨M,hM,hambient⟩ := bncdThm_transfer_canonical_interior_rows
    (δ := δ) hn hΛ hvStar hJ ha hX hs (by
      intro i
      refine ⟨K,hK,?_⟩
      intro ε hε p hp hgap f hf k hk j hkj
      obtain ⟨hlo,hhi,hr0,hr,hφ,hjet,_⟩ := hpiece ε hε i p (interior_subset hp)
      interval_cases k
      · cases j with
        | zero =>
          simp only [Function.iterate_zero,id_eq]
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl
          · rwa [abs_of_nonneg hr0]
          · exact hφ
          · have hpos := (inv_pos.mpr hK).trans_le hlo
            have low := Real.log_le_log (inv_pos.mpr hK) hlo
            have high := Real.log_le_log hpos hhi
            rw [Real.log_inv] at low
            exact abs_le.mpr ⟨by linarith [Real.log_le_sub_one_of_pos hK],
              by linarith [Real.log_le_sub_one_of_pos hK]⟩
          · rwa [abs_of_pos ((inv_pos.mpr hK).trans_le hlo)]
        | succ j =>
          simpa only [Function.iterate_zero,id_eq] using
            ((hjet f hf).2 hgap.le).1 (j+1) (by omega) (by omega)
      · simpa only [Function.iterate_one] using
          ((hjet f hf).2 hgap.le).2 j (by omega))
  let C := max K (max B M)
  have hKC : K ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hMC : M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hK.trans_le hKC
  refine ⟨δ,hδ,C,hC,?_⟩
  intro ε hε p hp
  obtain ⟨i,hi⟩ := hOn ε hε p hp
  obtain ⟨hlo,hhi,_,_,_,_,_⟩ := hpiece ε hε i p hi
  refine ⟨(inv_anti₀ hK hKC).trans hlo,hhi.trans hKC,?_⟩
  intro hgap
  have hcl := Cext206.bn17_mem_closure_interior (ha ε hε) (hX ε hε)
  have hreg (f : ℝ × ℝ → ℝ) (hf : f ∈ [r ε,φ ε,ω ε]) : ContDiffOn ℝ 3 f (D ε) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hs ε hε).2.2.2.1.of_le (by norm_num)
    · exact (hs ε hε).2.2.2.2.1
    · exact (hs ε hε).2.2.1.log (fun q hq => ((hs ε hε).2.2.2.2.2.1 q hq).ne')
  have row (f : ℝ × ℝ → ℝ) (hf : f ∈ [r ε,φ ε,ω ε]) (w : List Bool)
      (hw : w.length ≤ 3) (hk : w.count true ≤ 1) : |wordPartial (D ε) w f p| ≤ C := by
    rw [wordPartial_eq_canonical (hs ε hε).2.1 hcl w (hreg f hf) hw hp]
    have hmem : f ∈ [r ε,φ ε,ω ε,Ω ε] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢
      tauto
    exact (hambient ε hε p hp hgap f hmem _ hk _
      (by rw [word_counts w]; exact hw)).trans hMC
  refine ⟨?_,row _ (by simp) _ (by decide) (by decide),row _ (by simp) _ (by decide) (by decide)⟩
  intro f hf w hw
  by_cases hk : w.count true ≤ 1
  · exact row f hf w (hw.trans (by decide)) hk
  · have hboth : w.count true = 2 ∧ w.count false = 0 := by
      have he := word_counts w
      omega
    rw [wordPartial_eq_canonical (hs ε hε).2.1 hcl w (hreg f hf)
      (hw.trans (by decide)) hp,hboth.1,hboth.2]
    obtain ⟨hr,_,hφ,hω⟩ := hpure ε hε p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      simpa [Function.iterate_succ_apply] using
        (le_trans (by assumption : |partialU (D ε) (partialU (D ε) _) p| ≤ B) hBC)


/-- Graph node BNC09-07. Restriction preserves the
bounded second jets and the outgoing third derivatives on a closed
bulk piece. Exponentiating the bounded log-lapse jets supplies the
physical squared-lapse second jets required by the frozen equations. -/
theorem bnc0907_physical_bounds_on_closed_bulk {C : ℝ} (hC : 0 < C) :
    ∃ B ≥ C, ∀ {D S : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ},
      S ⊆ D → UniqueDiffOn ℝ S → IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ p ∈ S, Ω p ≤ C ∧
        (∀ f ∈ [r,φ,(fun q => Real.log (Ω q))], ∀ w : List Bool, w.length ≤ 2 →
          |wordPartial D w f p| ≤ C) ∧
        |wordPartial D [false,false,false] φ p| ≤ C ∧
        |wordPartial D [false,false,false] (fun q => Real.log (Ω q)) p| ≤ C) →
      GtCt14.JetDist 2 S Ω (fun _ => 0) B ∧
      GtCt14.JetDist 2 S r (fun _ => 0) B ∧
      GtCt14.JetDist 2 S φ (fun _ => 0) B ∧
      ∀ p ∈ S, |wordPartial S [false,false,false] φ p| ≤ B ∧
        |wordPartial S [false,false,false] (fun q => Real.log (Ω q)) p| ≤ B := by
  obtain ⟨K,_,hExp⟩ := GtCore148.gt22_expJets_uniform 2 C C hC.le hC.le
  let B := max C K
  have hCB : C ≤ B := le_max_left _ _
  refine ⟨B,hCB,?_⟩
  intro D S Λ Ω r φ hSD hS hs hrows
  let ω := fun p => Real.log (Ω p)
  have hpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < Ω p :=
    hs.2.2.2.2.2.1 p (hSD hp)
  have cr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have cφ : ContDiffOn ℝ 3 φ D := hs.2.2.2.2.1
  have cω : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have transfer {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D)
      (w : List Bool) (hw : w.length ≤ 3) :=
    GtCore148.gt22_words_subset hSD hS hs.2.1 w (hf.of_le (by exact_mod_cast hw))
  have bound (f : ℝ × ℝ → ℝ) (hf : f ∈ [r,φ,ω]) (hreg : ContDiffOn ℝ 3 f D) :
      GtCt14.JetDist 2 S f (fun _ => 0) C := by
    apply GtCore148.gt22_jetDist_of_words
    intro w hw p hp
    rw [transfer hreg w (hw.trans (by decide)) hp]
    exact (hrows p hp).2.1 f hf w hw
  have hexp := hExp S hS ω ((cω.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).mono hSD)
    (bound ω (by simp) cω) (fun p hp => by
      change Real.exp (Real.log (Ω p)) ≤ C
      rw [Real.exp_log (hpos p hp)]
      exact (hrows p hp).1)
  have heq : EqOn (fun p => Real.exp (ω p)) Ω S := fun p hp => Real.exp_log (hpos p hp)
  refine ⟨(hexp.congr heq (fun _ _ => rfl)).mono (le_max_right _ _),
    (bound r (by simp) cr).mono hCB,(bound φ (by simp) cφ).mono hCB,?_⟩
  intro p hp
  rw [transfer cφ [false,false,false] (by decide) hp,transfer cω [false,false,false] (by decide) hp]
  exact ⟨(hrows p hp).2.2.1.trans hCB,(hrows p hp).2.2.2.trans hCB⟩

end CriticalCollapse.BnChainD
