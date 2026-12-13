module

public import CriticalCollapse.Proofs.BnChainB.AlgebraBounds
public import CriticalCollapse.Proofs.BnChainB.LapseJets
public import CriticalCollapse.Proofs.BnChainC.CompactBounds

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set

/-- Graph node BNCD-THM (BNCD-CLOSE §3.5–3.8): the complete
one-sided higher-order closure on six pieces. Pure xi source rows
and the first-order package suffice. The equations derive every mixed
row and the lapse exponential derives every squared-lapse row. No
mixed or differentiated squared-lapse bound is an input. -/
theorem bncdThm_six_piece_analytic_closure
    {Λ δ m G : ℝ} {J : Set ℝ} {P : Fin 6 → ℝ → Set (ℝ × ℝ)}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hG : 0 < G)
    (hs : ∀ i ε, ε ∈ J → IsDoubleNullSolution 3 Λ (P i ε) (Ω ε) (r ε) (φ ε))
    (hcl : ∀ i ε, ε ∈ J → P i ε ⊆ closure (interior (P i ε)))
    (hr : ∀ i ε, ε ∈ J → ∀ p ∈ P i ε, δ ≤ p.2-p.1 → m*δ ≤ r ε p)
    (hbase : ∀ i ε, ε ∈ J → ∀ p ∈ P i ε,
      G⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ G ∧ |r ε p| ≤ G ∧ |φ ε p| ≤ G ∧
      |partialU (P i ε) (r ε) p| ≤ G ∧ |partialU (P i ε) (φ ε) p| ≤ G ∧
      |partialU (P i ε) (fun q => Real.log (Ω ε q)) p| ≤ G ∧
      |partialV (P i ε) (r ε) p| ≤ G ∧ |partialV (P i ε) (φ ε) p| ≤ G ∧
      |partialV (P i ε) (fun q => Real.log (Ω ε q)) p| ≤ G)
    (hpure : ∀ i : Fin 6, ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ P i ε, δ ≤ p.2-p.1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |((partialV (P i ε))^[k] (r ε)) p| ≤ M ∧
        |((partialV (P i ε))^[k] (φ ε)) p| ≤ M ∧
        |((partialV (P i ε))^[k] (fun q => Real.log (Ω ε q))) p| ≤ M) :
    ∃ K > 0, ∀ i : Fin 6, ∀ ε ∈ J, ∀ p ∈ P i ε, δ ≤ p.2-p.1 →
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ K) ∧
        (∀ k ≤ 2, |partialU (P i ε) (((partialV (P i ε))^[k]) f) p| ≤ K) := by
  classical
  choose M hM hPure using hpure
  let N := G+∑ i : Fin 6, M i
  have hGN : G ≤ N := by dsimp [N]; exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (hM i).le))
  have hN : 0 < N := hG.trans_le hGN
  have hMN (i : Fin 6) : M i ≤ N := by
    have hi := Finset.single_le_sum (fun j _ => (hM j).le) (Finset.mem_univ i)
    dsimp [N]
    linarith
  obtain ⟨A,hA,alg⟩ := BnChainB.bncdALG_from_jet_bounds Λ (m*δ) N (mul_pos hm hδ) hN.le
  obtain ⟨B,hB,lapse⟩ := BnChainB.bncdTU_lapse_jet_bound N N hN.le hN.le
  let K := max N (max A B)
  have hNK : N ≤ K := le_max_left _ _
  have hAK : A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hBK : B ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hN.trans_le hNK,?_⟩
  intro i ε hε p hp hoff f hf
  let D := P i ε
  let S := D ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
  have hsol := hs i ε hε
  obtain ⟨hlo,hhi,hrr,hpp,hru,hpu,hwu,hrv,hpv,hwv⟩ := hbase i ε hε p hp
  have hpos := hsol.2.2.2.2.2.1 p hp
  have hΩ : |Ω ε p| ≤ N := (show |Ω ε p| ≤ G by rwa [abs_of_pos hpos]).trans hGN
  have hlog : |Real.log (Ω ε p)| ≤ N := by
    have hinv : (Ω ε p)⁻¹ ≤ G := (inv_le_comm₀ hpos hG).mpr hlo
    apply (abs_le.mpr ⟨?_,?_⟩).trans hGN
    · linarith [Real.neg_inv_le_log hpos.le]
    · exact (Real.log_le_self hpos.le).trans hhi
  have mixed := alg D S (Ω ε) (r ε) (φ ε) hsol (hcl i ε hε) inter_subset_left
    (fun q hq => hr i ε hε q hq.1 hq.2)
    (fun q hq => by
      obtain ⟨_,hhi,hr,hp,hru,hpu,hwu,hrv,hpv,hwv⟩ := hbase i ε hε q hq.1
      have hΩq : |Ω ε q| ≤ N := (show |Ω ε q| ≤ G by rwa [abs_of_pos (hsol.2.2.2.2.2.1 q hq.1)]).trans hGN
      have h2 := hPure i ε hε q hq.1 hq.2 2 (by omega) (by omega)
      exact ⟨hr.trans hGN,hΩq,hru.trans hGN,hpu.trans hGN,hwu.trans hGN,
        hrv.trans hGN,hpv.trans hGN,hwv.trans hGN,
        h2.1.trans (hMN i),h2.2.1.trans (hMN i),h2.2.2.trans (hMN i)⟩)
  have Ωpure (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
      |((partialV D)^[k] (Ω ε)) p| ≤ K :=
    (lapse D (Ω ε) hsol.2.1 hsol.2.2.1 hsol.2.2.2.2.2.1 p hp hΩ
      (fun k hk1 hk3 => (hPure i ε hε p hp hoff k hk1 hk3).2.2.trans (hMN i))
      k hk1 hk3).trans hBK
  have hv (k : ℕ) (hk : k ≤ 3) :
      |((partialV D)^[k] (r ε)) p| ≤ K ∧ |((partialV D)^[k] (φ ε)) p| ≤ K ∧
      |((partialV D)^[k] (fun q => Real.log (Ω ε q))) p| ≤ K ∧
      |((partialV D)^[k] (Ω ε)) p| ≤ K := by
    by_cases hz : k=0
    · subst k
      exact ⟨hrr.trans (hGN.trans hNK),hpp.trans (hGN.trans hNK),hlog.trans hNK,hΩ.trans hNK⟩
    · obtain ⟨hr,hp',hw⟩ := hPure i ε hε p hp hoff k (by omega) hk
      exact ⟨hr.trans ((hMN i).trans hNK),hp'.trans ((hMN i).trans hNK),
        hw.trans ((hMN i).trans hNK),Ωpure k (by omega) hk⟩
  have hu (k : ℕ) (hk : k ≤ 2) := mixed p ⟨hp,hoff⟩ k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with hf | hf | hf | hf <;> subst f
  · exact ⟨fun k hk => (hv k hk).1,fun k hk => (hu k hk).1.trans hAK⟩
  · exact ⟨fun k hk => (hv k hk).2.1,fun k hk => (hu k hk).2.1.trans hAK⟩
  · exact ⟨fun k hk => (hv k hk).2.2.1,fun k hk => (hu k hk).2.2.1.trans hAK⟩
  · exact ⟨fun k hk => (hv k hk).2.2.2,fun k hk => (hu k hk).2.2.2.trans hAK⟩

end CriticalCollapse.BnChainC
