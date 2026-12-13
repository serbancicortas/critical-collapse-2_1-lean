module

public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section

namespace CriticalCollapse
namespace Geom

open Metric

theorem tauM_mono (p q : ℝ × ℝ) (h : bLe q p) : tauM q ≤ tauM p := by
  unfold tauM; obtain ⟨h1, h2⟩ := h; linarith

theorem bPast_closure_M {u₁ uS X₂ : ℝ} {S : Set (ℝ × ℝ)} (hS : IsBPast (kM u₁ uS X₂) S) :
    IsBPast (kM u₁ uS X₂) (closure S ∩ kM u₁ uS X₂) := by
  refine ⟨fun x hx => hx.2, fun p hp q hqK hqp => ⟨?_, hqK⟩⟩
  let g : ℝ × ℝ → ℝ × ℝ := fun x =>
    (min (max q.1 x.1) x.2, max (min (max q.1 x.1) x.2) (min q.2 x.2))
  have hA : Continuous (fun x : ℝ × ℝ => min (max q.1 x.1) x.2) :=
    (continuous_const.max continuous_fst).min continuous_snd
  have hg : Continuous g := hA.prodMk (hA.max (continuous_const.min continuous_snd))
  refine mem_closure_of_retract hg (fun x hx => ?_) hp.1 ?_
  · obtain ⟨hq1, hq2, hq3, hq4⟩ := hqK
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hS.1 hx
    have a1 : u₁ ≤ min (max q.1 x.1) x.2 := le_min (le_max_of_le_left hq1) (by linarith)
    have a2 : min (max q.1 x.1) x.2 ≤ uS := le_trans (min_le_left _ _) (max_le hq2 hx2)
    have a3 : min (max q.1 x.1) x.2 ≤ x.2 := min_le_right _ _
    have a4 : x.1 ≤ min (max q.1 x.1) x.2 := le_min (le_max_right _ _) hx3
    have b1 : max (min (max q.1 x.1) x.2) (min q.2 x.2) ≤ x.2 := max_le a3 (min_le_right _ _)
    refine hS.2 x hx _ ⟨a1, a2, le_max_left _ _, by linarith⟩ ⟨a4, b1⟩
  · obtain ⟨-, -, hq3, -⟩ := hqK
    have e1 : max q.1 p.1 = q.1 := max_eq_left hqp.1
    have e2 : min q.1 p.2 = q.1 := min_eq_left (le_trans hq3 hqp.2)
    have e3 : min q.2 p.2 = q.2 := min_eq_left hqp.2
    show (min (max q.1 p.1) p.2, max (min (max q.1 p.1) p.2) (min q.2 p.2)) = q
    rw [e1, e2, e3, max_eq_right hq3]

/-- Graph node GT-CONT-BP, type M: on
`K_M = {u₁ ≤ u ≤ u_*, u ≤ ξ ≤ X₂}` (`u₁ < u_* < X₂`) with `τ = ξ - u` and data set
`𝔇_M = Γ_K ∪ C_*`:
(i) the closure in `K_M` of a b-past set is b-past;
(ii) `J_b(p) ∩ K_M` is compact and convex, and lies in every b-past `S ∋ p`;
(iii) every `q` in a b-past `P` with `τ(q) > 0` is a limit of points of `J_b(q) ∩ P` with
smaller `τ`;
(iv) for compact b-past `P`, `P ∩ {τ ≤ t}` is b-past and compact, and for `t ≥ 0` it equals
`cl(P ∩ {τ < t}) ∪ (P ∩ {τ = 0})`;
(v) for b-past `S`, b-past `Z ⊆ S` with `𝔇_M ∩ S ⊆ Z`, and `q ∈ S`: the `+u` ray
`{(u, ξ_q) : u_q ≤ u ≤ min(u_*, ξ_q)}` lies in `S`, its endpoint lies in `𝔇_M ∩ Z`, and
`{u : (u, ξ_q) ∈ Z}` is an up-set of the ray; the `-ξ` ray `{(u_q, ξ) : u_q ≤ ξ ≤ ξ_q}` lies in
`S`, its endpoint `(u_q, u_q)` lies in `𝔇_M ∩ Z`, and its intersection with `Z` is a down-set
of the ray. -/
theorem gtContBp_typeM (u₁ uS X₂ : ℝ) (_h1 : u₁ < uS) (_h2 : uS < X₂) :
    (∀ S, IsBPast (kM u₁ uS X₂) S → IsBPast (kM u₁ uS X₂) (closure S ∩ kM u₁ uS X₂)) ∧
    (∀ p ∈ kM u₁ uS X₂, IsCompact (bCone p ∩ kM u₁ uS X₂) ∧
      Convex ℝ (bCone p ∩ kM u₁ uS X₂)) ∧
    (∀ S, IsBPast (kM u₁ uS X₂) S → ∀ p ∈ S, bCone p ∩ kM u₁ uS X₂ ⊆ S) ∧
    (∀ P, IsBPast (kM u₁ uS X₂) P → ∀ q ∈ P, 0 < tauM q →
      q ∈ closure {x | x ∈ bCone q ∩ P ∧ tauM x < tauM q}) ∧
    (∀ P, IsBPast (kM u₁ uS X₂) P → IsCompact P → ∀ t : ℝ,
      IsBPast (kM u₁ uS X₂) (P ∩ {q | tauM q ≤ t}) ∧
      IsCompact (P ∩ {q | tauM q ≤ t}) ∧
      (0 ≤ t → P ∩ {q | tauM q ≤ t} =
        closure (P ∩ {q | tauM q < t}) ∪ (P ∩ {q | tauM q = 0}))) ∧
    (∀ S Z, IsBPast (kM u₁ uS X₂) S → IsBPast (kM u₁ uS X₂) Z → Z ⊆ S →
      dataM u₁ uS X₂ ∩ S ⊆ Z → ∀ q ∈ S,
        (∀ u, q.1 ≤ u → u ≤ min uS q.2 → ((u, q.2) : ℝ × ℝ) ∈ S) ∧
        ((min uS q.2, q.2) : ℝ × ℝ) ∈ dataM u₁ uS X₂ ∩ Z ∧
        (∀ u u', ((u, q.2) : ℝ × ℝ) ∈ Z → u ≤ u' → u' ≤ min uS q.2 →
          ((u', q.2) : ℝ × ℝ) ∈ Z) ∧
        (∀ ξ, q.1 ≤ ξ → ξ ≤ q.2 → ((q.1, ξ) : ℝ × ℝ) ∈ S) ∧
        ((q.1, q.1) : ℝ × ℝ) ∈ dataM u₁ uS X₂ ∩ Z ∧
        (∀ ξ ξ', ((q.1, ξ) : ℝ × ℝ) ∈ Z → q.1 ≤ ξ' → ξ' ≤ ξ → ((q.1, ξ') : ℝ × ℝ) ∈ Z)) := by
  have happrox : ∀ P, IsBPast (kM u₁ uS X₂) P → ∀ q ∈ P, 0 < tauM q →
      q ∈ closure {x | x ∈ bCone q ∩ P ∧ tauM x < tauM q} := by
    intro P hP q hq hτ
    have hτ' : 0 < q.2 - q.1 := hτ
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.1 hq
    rcases lt_or_eq_of_le hq2 with hlt | heq
    · refine mem_closure_of_shift_u (H := min (uS - q.1) (q.2 - q.1))
        (lt_min (by linarith) hτ') (fun η hη hηH => ?_)
      have e1 : η ≤ uS - q.1 := le_trans hηH (min_le_left _ _)
      have e2 : η ≤ q.2 - q.1 := le_trans hηH (min_le_right _ _)
      have hb : bLe ((q.1 + η, q.2) : ℝ × ℝ) q := ⟨show q.1 ≤ q.1 + η by linarith, le_rfl⟩
      refine ⟨⟨hb, hP.2 q hq _ ⟨show u₁ ≤ q.1 + η by linarith, show q.1 + η ≤ uS by linarith,
        show q.1 + η ≤ q.2 by linarith, hq4⟩ hb⟩, ?_⟩
      show q.2 - (q.1 + η) < q.2 - q.1
      linarith
    · refine mem_closure_of_shift_v (H := q.2 - q.1) hτ' (fun η hη hηH => ?_)
      have hb : bLe ((q.1, q.2 - η) : ℝ × ℝ) q := ⟨le_rfl, show q.2 - η ≤ q.2 by linarith⟩
      refine ⟨⟨hb, hP.2 q hq _ ⟨hq1, hq2, show q.1 ≤ q.2 - η by linarith,
        show q.2 - η ≤ X₂ by linarith⟩ hb⟩, ?_⟩
      show q.2 - η - q.1 < q.2 - q.1
      linarith
  refine ⟨fun S hS => bPast_closure_M hS, fun p _ => ⟨?_, ?_⟩,
    fun S hS p hp x hx => hS.2 p hp x hx.2 hx.1, happrox, fun P hP hPc t => ?_,
    fun S Z hS hZ hZS hDZ q hq => ?_⟩
  · rw [Set.inter_comm]; exact (isCompact_kM _ _ _).inter_right (isClosed_bCone p)
  · intro x hx y hy a b ha hb hab
    obtain ⟨⟨hx1, hx2⟩, ⟨hx3, hx4, hx5, hx6⟩⟩ := hx
    obtain ⟨⟨hy1, hy2⟩, ⟨hy3, hy4, hy5, hy6⟩⟩ := hy
    have e : ∀ c : ℝ, c = a * c + b * c := fun c => by rw [← add_mul, hab, one_mul]
    simp only [bCone, bLe, kM, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [e p.1]; exact convComb_le ha hb hx1 hy1
    · rw [e p.2]; exact convComb_le ha hb hx2 hy2
    · rw [e u₁]; exact convComb_le ha hb hx3 hy3
    · rw [e uS]; exact convComb_le ha hb hx4 hy4
    · exact convComb_le ha hb hx5 hy5
    · rw [e X₂]; exact convComb_le ha hb hx6 hy6
  · have hc : Continuous tauM := by
      show Continuous (fun q : ℝ × ℝ => q.2 - q.1)
      fun_prop
    exact sublevel_of_approx (K := kM u₁ uS X₂) (τ := tauM) hc
      (fun q ⟨_, _, h3, _⟩ => by unfold tauM; linarith) tauM_mono
      (happrox P hP) hP hPc t
  · obtain ⟨hq1, hq2, hq3, hq4⟩ := hS.1 hq
    have hm1 : min uS q.2 ≤ uS := min_le_left _ _
    have hm2 : min uS q.2 ≤ q.2 := min_le_right _ _
    have hm3 : q.1 ≤ min uS q.2 := le_min hq2 hq3
    have rayU : ∀ u, q.1 ≤ u → u ≤ min uS q.2 → ((u, q.2) : ℝ × ℝ) ∈ S := fun u h1 h2 =>
      hS.2 q hq _ ⟨show u₁ ≤ u by linarith, show u ≤ uS by linarith,
        show u ≤ q.2 by linarith, hq4⟩ ⟨h1, le_rfl⟩
    have rayV : ∀ ξ, q.1 ≤ ξ → ξ ≤ q.2 → ((q.1, ξ) : ℝ × ℝ) ∈ S := fun ξ h1 h2 =>
      hS.2 q hq _ ⟨hq1, hq2, h1, show ξ ≤ X₂ by linarith⟩ ⟨le_rfl, h2⟩
    have dU : ((min uS q.2, q.2) : ℝ × ℝ) ∈ dataM u₁ uS X₂ := by
      rcases le_total q.2 uS with h | h
      · rw [min_eq_right h]
        exact Or.inl ⟨rfl, show u₁ ≤ q.2 by linarith, h⟩
      · rw [min_eq_left h]
        exact Or.inr ⟨rfl, ⟨h, hq4⟩⟩
    have dV : ((q.1, q.1) : ℝ × ℝ) ∈ dataM u₁ uS X₂ := Or.inl ⟨rfl, hq1, hq2⟩
    refine ⟨rayU, ⟨dU, hDZ ⟨dU, rayU _ hm3 le_rfl⟩⟩, fun u u' hu h1 h2 => ?_, rayV,
      ⟨dV, hDZ ⟨dV, rayV q.1 le_rfl hq3⟩⟩, fun ξ ξ' hξ h1 h2 => ?_⟩
    · obtain ⟨hu1, -, -, -⟩ := hZ.1 hu
      exact hZ.2 _ hu _ ⟨show u₁ ≤ u' by simp only at hu1; linarith,
        show u' ≤ uS by linarith, show u' ≤ q.2 by linarith, hq4⟩ ⟨h1, le_rfl⟩
    · obtain ⟨-, -, -, hξ4⟩ := hZ.1 hξ
      exact hZ.2 _ hξ _ ⟨hq1, hq2, h1, show ξ' ≤ X₂ by simp only at hξ4; linarith⟩
        ⟨le_rfl, h2⟩

end Geom
end CriticalCollapse
