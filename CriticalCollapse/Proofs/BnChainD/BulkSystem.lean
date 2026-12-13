module

public import CriticalCollapse.Proofs.BnChainD.BulkNonlinear

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set

/-- Graph node BNC09-07: close both bulk
transport rows in their required order. The scalar second jet first
becomes equicontinuous; it then supplies the forcing in the lapse
row. Only the lower jets are assumed Lipschitz. The initial data
need equicontinuity, with no third-u derivative at the initial curve. -/
theorem bnc0907_coupled_bulk {a b H ρ C L M Λ : ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {v : ℕ → ℝ × ℝ → Fin 9 → ℝ} {y w : ℕ → ℝ → ℝ → ℝ}
    (hv : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H, ‖v n p‖ ≤ C ∧ ρ ≤ v n p 0)
    (hLip : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H, ∀ q ∈ Icc a b ×ˢ Icc 0 H,
      dist (v n p) (v n q) ≤ L*dist p q)
    (hy : ∀ n, ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 H, |y n u t| ≤ M)
    (hw : ∀ n, ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 H, |w n u t| ≤ M)
    (hode : ∀ n, ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 H,
      HasDerivWithinAt (y n u)
        (-(v n (u,t) 2/(2*v n (u,t) 0))*y n u t-
          (v n (u,t) 3*v n (u,t) 6+3*v n (u,t) 1*v n (u,t) 7+
            v n (u,t) 4*v n (u,t) 5)/(2*v n (u,t) 0)) (Icc 0 H) t)
    (hwode : ∀ n, ∀ u ∈ Icc a b, ∀ t ∈ Icc 0 H,
      HasDerivWithinAt (w n u)
        (-(y n u t*v n (u,t) 6+v n (u,t) 5*v n (u,t) 7)+Λ/2*v n (u,t) 8)
        (Icc 0 H) t)
    (hinit : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ u ∈ Icc a b, ∀ z ∈ Icc a b,
      |u-z| < δ → |y n u 0-y n z 0| ≤ ε ∧ |w n u 0-w n z 0| ≤ ε) :
    (∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < δ →
        |y n p.1 p.2-y n q.1 q.2| < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < δ →
        |w n p.1 p.2-w n q.1 q.2| < ε) := by
  let S := Icc a b ×ˢ Icc 0 H
  let α := fun n u t => -(v n (u,t) 2/(2*v n (u,t) 0))
  let β := fun n u t => -(v n (u,t) 3*v n (u,t) 6+
    3*v n (u,t) 1*v n (u,t) 7+v n (u,t) 4*v n (u,t) 5)/(2*v n (u,t) 0)
  have hcoord (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S) (i : Fin 9) : |v n p i| ≤ C :=
    (norm_le_pi_norm (v n p) i).trans (hv n p hp).1
  have hbounds (n : ℕ) (u : ℝ) (hu : u ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 H) :
      |α n u t| ≤ C/(2*ρ) ∧ |β n u t| ≤ 5*C^2/(2*ρ) := by
    have hp : (u,t) ∈ S := ⟨hu,ht⟩
    have hr0 := hρ.trans_le (hv n (u,t) hp).2
    have den : 0 < 2*v n (u,t) 0 := by positivity
    constructor
    · dsimp only [α]
      rw [abs_neg,abs_div,abs_of_pos den]
      exact div_le_div₀ hC (hcoord n (u,t) hp 2) (by positivity) (by linarith [(hv n (u,t) hp).2])
    · dsimp only [β]
      rw [abs_div,abs_neg,abs_of_pos den]
      apply div_le_div₀ (by positivity) _ (by positivity) (by linarith [(hv n (u,t) hp).2])
      calc
        _ ≤ |v n (u,t) 3| * |v n (u,t) 6|+3*|v n (u,t) 1| * |v n (u,t) 7|+
            |v n (u,t) 4| * |v n (u,t) 5| := by
              grw [abs_add_le,abs_add_le]
              norm_num [abs_mul]
        _ ≤ C*C+3*C*C+C*C := by gcongr <;> exact hcoord n (u,t) hp _
        _ = 5*C^2 := by ring
  have hc := bnc0907_scalar_coefficients hρ hL hv hLip
  have hαec : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ u ∈ Icc a b, ∀ z ∈ Icc a b,
      |u-z| < δ → ∀ t ∈ Icc 0 H, |α n u t-α n z t| ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hc.1 ε hε
    refine ⟨δ,hδ,?_⟩
    intro n u hu z hz huz t ht
    exact (hd n (u,t) ⟨hu,ht⟩ (z,t) ⟨hz,ht⟩ (by simpa [Prod.dist_eq,Real.dist_eq] using huz)).le
  have hβec : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ u ∈ Icc a b, ∀ z ∈ Icc a b,
      |u-z| < δ → ∀ t ∈ Icc 0 H, |β n u t-β n z t| ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hc.2 ε hε
    refine ⟨δ,hδ,?_⟩
    intro n u hu z hz huz t ht
    exact (hd n (u,t) ⟨hu,ht⟩ (z,t) ⟨hz,ht⟩ (by simpa [Prod.dist_eq,Real.dist_eq] using huz)).le
  have hye := bnc0907_bulk_equicontinuity (by positivity : 0 ≤ C/(2*ρ))
    (by positivity : 0 ≤ 5*C^2/(2*ρ)) hM
    (y := y) (α := α) (β := β)
    (by simpa only [α,β,sub_eq_add_neg,neg_div] using hode)
    (fun n u hu t ht => (hbounds n u hu t ht).1)
    (fun n u hu t ht => (hbounds n u hu t ht).2) hy hαec hβec
    (fun ε hε => by
      obtain ⟨δ,hδ,hd⟩ := hinit ε hε
      exact ⟨δ,hδ,fun n u hu z hz huz => (hd n u hu z hz huz).1⟩)
  refine ⟨hye,?_⟩
  let K : Set ((Fin 9 → ℝ) × ℝ) := Metric.closedBall 0 C ×ˢ Icc (-M) M
  have hK : IsCompact K := (isCompact_closedBall (0 : Fin 9 → ℝ) C).prod isCompact_Icc
  let F : ((Fin 9 → ℝ) × ℝ) → ℝ := fun z => -(z.2*z.1 6+z.1 5*z.1 7)+Λ/2*z.1 8
  have hF : ContinuousOn F K := by fun_prop
  have hmem : ∀ n, MapsTo (fun p => (v n p,y n p.1 p.2)) S K := by
    intro n p hp
    exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using (hv n p hp).1,
      abs_le.mp (hy n p.1 hp.1 p.2 hp.2)⟩
  have hinput : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ S, ∀ q ∈ S,
      dist p q < δ → dist (v n p,y n p.1 p.2) (v n q,y n q.1 q.2) < ε := by
    intro ε hε
    obtain ⟨η,hη,hd⟩ := hye ε hε
    refine ⟨min η (ε/(L+1)),lt_min hη (by positivity),?_⟩
    intro n p hp q hq hpq
    rw [Prod.dist_eq,max_lt_iff]
    constructor
    · have hh := (lt_div_iff₀ (by positivity : 0 < L+1)).mp (hpq.trans_le (min_le_right _ _))
      nlinarith [hLip n p hp q hq,dist_nonneg (x := p) (y := q)]
    · simpa only [Real.dist_eq] using hd n p hp q hq (hpq.trans_le (min_le_left _ _))
  have hforce := bnc0907_compact_expression hK hF hmem hinput
  let B := M*C+C^2+|Λ|/2*C
  have hforceBound (n : ℕ) (u : ℝ) (hu : u ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 H) :
      |F (v n (u,t),y n u t)| ≤ B := by
    have hp : (u,t) ∈ S := ⟨hu,ht⟩
    calc
      _ ≤ |y n u t| * |v n (u,t) 6|+|v n (u,t) 5| * |v n (u,t) 7|+
          |Λ|/2*|v n (u,t) 8| := by
            dsimp only [F]
            grw [abs_add_le,abs_neg,abs_add_le]
            norm_num [abs_mul,abs_div]
      _ ≤ M*C+C*C+|Λ|/2*C := by gcongr <;> first | exact hy n u hu t ht | exact hcoord n (u,t) hp _
      _ = B := by dsimp [B]; ring
  apply bnc0907_bulk_equicontinuity (K := 0) (B := B) (M := M)
    le_rfl (by dsimp [B]; positivity) hM (y := w)
    (α := fun _ _ _ => 0) (β := fun n u t => F (v n (u,t),y n u t))
  · simpa only [zero_mul,zero_add,F] using hwode
  · intros; simp
  · exact hforceBound
  · exact hw
  · intro ε hε
    refine ⟨1,zero_lt_one,?_⟩
    intros; simpa using hε.le
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hforce ε hε
    refine ⟨δ,hδ,?_⟩
    intro n u hu z hz huz t ht
    exact (hd n (u,t) ⟨hu,ht⟩ (z,t) ⟨hz,ht⟩ (by simpa [Prod.dist_eq,Real.dist_eq] using huz)).le
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hinit ε hε
    exact ⟨δ,hδ,fun n u hu z hz huz => (hd n u hu z hz huz).2⟩

end CriticalCollapse.BnChainD
