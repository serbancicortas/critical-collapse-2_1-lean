module

public import CriticalCollapse.Proofs.BnChainD.BulkClearance
public import CriticalCollapse.Proofs.BnChainD.BulkPredecessorRows

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GGGou2 GtCt14 Elem

private theorem bnc0907_bulk_geometry_at_clearance {a c X δ : ℝ}
    (ha : a < c) (hδ : 0 < δ) (hX : c+δ ≤ X) :
    let S := bnc04Domain a c X ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
    Convex ℝ S ∧ UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) := by
  intro S
  let gap : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  have hconv : Convex ℝ S :=
    (Cext206.bn17_convex _ _ _).inter ((convex_Ici δ).linear_preimage gap)
  let O := (Prod.fst ⁻¹' Ioo a c ∩ (fun p : ℝ × ℝ => p.2-p.1) ⁻¹' Ioi δ) ∩
    Prod.snd ⁻¹' Iio X
  have ho : IsOpen O := ((isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioi.preimage (continuous_snd.sub continuous_fst))).inter
    (isOpen_Iio.preimage continuous_snd)
  have hsub : O ⊆ S := by
    intro p hp
    change ((a < p.1 ∧ p.1 < c) ∧ δ < p.2-p.1) ∧ p.2 < X at hp
    exact ⟨⟨hp.1.1.1.le,hp.1.1.2.le,by linarith [hp.1.2],hp.2.le⟩,hp.1.2.le⟩
  have hne : (interior S).Nonempty := by
    refine ⟨((a+c)/2,(a+3*c)/4+δ),interior_maximal hsub ho ?_⟩
    change ((a < (a+c)/2 ∧ (a+c)/2 < c) ∧ δ < (a+3*c)/4+δ-(a+c)/2) ∧
      (a+3*c)/4+δ < X
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  have hd := uniqueDiffOn_convex hconv hne
  have hcl : S ⊆ closure (interior S) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  exact ⟨hconv,hd,hcl⟩

/-- Graph node BNC09-07. On the selected closed
bulk, the one-incoming-derivative estimates and the four incoming
transport estimates imply the physical second-jet bounds. The same
bounds furnish the Lipschitz rows and the two Grönwall moduli. -/
theorem bnc0907_selected_bulk_from_ambient_estimates
    {Λ a δ T m B K : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hK : 0 < K) :
    ∃ C > 0, ∃ L : NNReal, ∀ {c X : ℕ → ℝ} {Ω r φ : ℕ → ℝ × ℝ → ℝ},
    (∀ n, a < c n) → (∀ n, c n+δ ≤ X n) → (∀ n, X n-a ≤ T) →
    let D := fun n => bnc04Domain a (c n) (X n)
    let S := fun n => D n ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
    let ω := fun n p => Real.log (Ω n p)
    let y := fun n => partialU (D n) (partialU (D n) (φ n))
    let z := fun n => partialU (D n) (partialU (D n) (ω n))
    (∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n)) →
    (∀ n p, p ∈ D n → m ≤ partialV (D n) (r n) p ∧ m*(p.2-p.1) ≤ r n p) →
    (∀ n p, p ∈ D n →
      K⁻¹ ≤ Ω n p ∧ Ω n p ≤ K ∧ 0 ≤ r n p ∧ r n p ≤ K ∧ |φ n p| ≤ K ∧
      ∀ f ∈ [r n,φ n,ω n,Ω n],
        (|partialU (D n) f p| + |partialV (D n) f p| ≤ K) ∧
        (δ ≤ p.2-p.1 →
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (D n))^[j] f) p| ≤ K) ∧
          (∀ j : ℕ, j ≤ 2 → |partialU (D n) ((partialV (D n))^[j] f) p| ≤ K))) →
    (∀ n p, p ∈ D n →
      |partialU (D n) (partialU (D n) (r n)) p| ≤ B ∧
      |partialU (D n) (partialU (D n) (partialU (D n) (r n))) p| ≤ B ∧
      (δ ≤ p.2-p.1 → |y n p| ≤ B) ∧ |z n p| ≤ B) →
    (∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ u ∈ Icc a (c n), ∀ v ∈ Icc a (c n),
      |u-v| < d → |y n (u,u+δ)-y n (v,v+δ)| ≤ ε ∧
        |z n (u,u+δ)-z n (v,v+δ)| ≤ ε) →
    (∀ n p, p ∈ S n →
      C⁻¹ ≤ Ω n p ∧ m ≤ partialV (D n) (r n) p ∧ m*δ ≤ r n p ∧
      ∀ f ∈ [Ω n,r n,φ n,ω n], ∀ w : List Bool, w.length ≤ 2 →
        |wordPartial (D n) w f p| ≤ C) ∧
    (∀ n,
      LipschitzOnWith L (partialV (D n) (partialV (D n) (φ n))) (S n) ∧
      LipschitzOnWith L (partialV (D n) (partialV (D n) (ω n))) (S n) ∧
      LipschitzOnWith L (partialU (D n) (partialV (D n) (ω n))) (S n) ∧
      LipschitzOnWith L (fun p =>
        -(partialU (D n) (r n) p*partialV (D n) (φ n) p+
          partialV (D n) (r n) p*partialU (D n) (φ n) p)/(2*r n p)) (S n) ∧
      LipschitzOnWith L (partialU (D n) (partialU (D n) (r n))) (S n) ∧
      LipschitzOnWith L (partialU (D n) (partialV (D n) (r n))) (S n) ∧
      LipschitzOnWith L (partialV (D n) (partialV (D n) (r n))) (S n)) ∧
    ∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ p ∈ S n, ∀ q ∈ S n, dist p q < d →
      |y n p-y n q| < ε ∧ |z n p-z n q| < ε := by
  let A := max K B
  have hKA : K ≤ A := le_max_left _ _
  have hBA : B ≤ A := le_max_right _ _
  have hA : 0 < A := hK.trans_le hKA
  obtain ⟨C,hAC,hphys⟩ := bnc0907_physical_bounds_on_closed_bulk hA
  have hC := hA.trans_le hAC
  obtain ⟨L,hL⟩ := bnc0907_closed_lipschitz_of_clearance_rows (Λ := Λ)
    (inv_pos.mpr hK) (mul_pos hm hδ) hC.le
  refine ⟨C,hC,L,?_⟩
  intro c X Ω r φ ha hwidth hspan D S ω y z hs hrad hout hin hstart
  have cr (n : ℕ) : ContDiffOn ℝ 3 (r n) (D n) := (hs n).2.2.2.1.of_le (by norm_num)
  have cw (n : ℕ) : ContDiffOn ℝ 3 (ω n) (D n) := (hs n).2.2.1.log
    (fun p hp => ((hs n).2.2.2.2.2.1 p hp).ne')
  have second (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S n)
      (f : ℝ × ℝ → ℝ) (hf : f ∈ [r n,φ n,ω n])
      (w : List Bool) (hw : w.length ≤ 2) : |wordPartial (D n) w f p| ≤ A := by
    obtain ⟨hlo,hhi,hr0,hr,hφ,hj⟩ := hout n p hp.1
    have hreg : ContDiffOn ℝ 3 f (D n) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact cr n
      · exact (hs n).2.2.2.2.1
      · exact cw n
    have hmem : f ∈ [r n,φ n,ω n,Ω n] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢
      tauto
    have hcl := Cext206.bn17_mem_closure_interior (ha n) (show c n < X n by linarith [hwidth n])
    rw [wordPartial_eq_canonical (hs n).2.1 hcl w hreg (hw.trans (by decide)) hp.1]
    have he := word_counts w
    have hc : w.count true ≤ 2 := by omega
    interval_cases w.count true
    · have j : w.count false ≤ 2 := by omega
      by_cases hz : w.count false = 0
      · simp only [hz, Function.iterate_zero, id_eq]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact (show |r n p| ≤ K by rwa [abs_of_nonneg hr0]).trans hKA
        · exact hφ.trans hKA
        · have low := Real.log_le_log (inv_pos.mpr hK) hlo
          have high := Real.log_le_log ((inv_pos.mpr hK).trans_le hlo) hhi
          rw [Real.log_inv] at low
          exact (abs_le.mpr ⟨by linarith [Real.log_le_sub_one_of_pos hK],
            by linarith [Real.log_le_sub_one_of_pos hK]⟩ : |ω n p| ≤ K).trans hKA
      · exact (((hj f hmem).2 hp.2).1 _ (by omega) (by omega)).trans hKA
    · simpa only [Function.iterate_one] using
        (((hj f hmem).2 hp.2).2 (w.count false) (by omega)).trans hKA
    · have hz : w.count false = 0 := by omega
      simp only [hz,Function.iterate_zero,id_eq,Function.iterate_succ_apply]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (hin n p hp.1).1.trans hBA
      · exact ((hin n p hp.1).2.2.1 hp.2).trans hBA
      · exact (hin n p hp.1).2.2.2.trans hBA
  have geom (n : ℕ) := bnc0907_bulk_geometry_at_clearance (ha n) hδ (hwidth n)
  have hjet (n : ℕ) := hphys (D := D n) (S := S n) inter_subset_left (geom n).2.1 (hs n)
    (by
      intro p hp
      obtain ⟨_,hhi,_,_,_,hj⟩ := hout n p hp.1
      exact ⟨hhi.trans hKA,fun f hf w hw => second n p hp f hf w hw,
        (((hj (φ n) (by simp)).2 hp.2).1 3 (by decide) le_rfl).trans hKA,
        (((hj (ω n) (by simp)).2 hp.2).1 3 (by decide) le_rfl).trans hKA⟩)
  have bound (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S n)
      (f : ℝ × ℝ → ℝ) (hf : f ∈ [Ω n,r n,φ n,ω n])
      (w : List Bool) (hw : w.length ≤ 2) : |wordPartial (D n) w f p| ≤ C := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rw [← GtCore148.gt22_words_subset (show S n ⊆ D n from inter_subset_left)
        (geom n).2.1 (hs n).2.1 w ((hs n).2.2.1.of_le (by exact_mod_cast hw.trans (by decide : 2 ≤ 3))) hp]
      exact GtCore148.gt22_words_of_jetDist w (hjet n).1 hw p hp
    · exact (second n p hp _ (by simp) w hw).trans hAC
    · exact (second n p hp _ (by simp) w hw).trans hAC
    · exact (second n p hp _ (by simp) w hw).trans hAC
  have lower (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S n) :
      K⁻¹ ≤ Ω n p ∧ m*δ ≤ r n p :=
    ⟨(hout n p hp.1).1,(mul_le_mul_of_nonneg_left hp.2 hm.le).trans (hrad n p hp.1).2⟩
  refine ⟨(fun n p hp =>
    ⟨(inv_anti₀ hK (hKA.trans hAC)).trans (lower n p hp).1,(hrad n p hp.1).1,
      (lower n p hp).2,bound n p hp⟩),?_⟩
  have strict (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ D n) (hg : δ < p.2-p.1) :
      (∀ f ∈ [Ω n,r n,φ n], ∀ w : List Bool, w.length ≤ 2 →
        |wordPartial (D n) w f p| ≤ C) ∧
      |wordPartial (D n) [false,false,false] (φ n) p| ≤ C ∧
      |wordPartial (D n) [false,false,false] (ω n) p| ≤ C := by
    have rows := (hout n p hp).2.2.2.2.2
    refine ⟨fun f hf w hw => bound n p ⟨hp,hg.le⟩ f ?_ w hw,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢
      tauto
    · exact ((((rows (φ n) (by simp)).2 hg.le).1 3 (by decide) le_rfl).trans hKA).trans hAC
    · exact ((((rows (ω n) (by simp)).2 hg.le).1 3 (by decide) le_rfl).trans hKA).trans hAC
  exact ⟨(fun n => hL (ha n) hδ (hwidth n) (hs n) (lower n) (strict n)),
    bnc0907_closed_transport_of_clearance_rows hδ (inv_pos.mpr hK) (mul_pos hm hδ)
      hC.le ha hwidth hspan hs lower (fun n p hp hg => (strict n p hp hg).1) hstart⟩

end CriticalCollapse.BnChainD
