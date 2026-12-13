module

public import CriticalCollapse.Proofs.BnChainD.BulkNonlinear
public import CriticalCollapse.Proofs.BnChainD.MovingTransportModulus

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC09-07. Step from the scalar transport
to the log-lapse transport on closed characteristics of varying lengths.
The lower jets determine both scalar coefficients and, together with the
scalar limit modulus, the forcing in the lapse equation. -/
theorem bnc0907_coupled_bulk_moving_lengths
    {T ρ C L M Λ : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {U : ℕ → Set ℝ} {H : ℕ → ℝ → ℝ}
    {v : ℕ → ℝ × ℝ → Fin 9 → ℝ} {y w : ℕ → ℝ → ℝ → ℝ}
    (hH : ∀ n u, u ∈ U n → H n u ≤ T) :
    let S := fun n => {p : ℝ × ℝ | p.1 ∈ U n ∧ p.2 ∈ Icc 0 (H n p.1)}
    (∀ n p, p ∈ S n → ‖v n p‖ ≤ C ∧ ρ ≤ v n p 0) →
    (∀ n p q, p ∈ S n → q ∈ S n → dist (v n p) (v n q) ≤ L*dist p q) →
    (∀ n p, p ∈ S n → |y n p.1 p.2| ≤ M ∧ |w n p.1 p.2| ≤ M) →
    (∀ n u, u ∈ U n → ∀ t ∈ Icc 0 (H n u),
      HasDerivWithinAt (y n u)
        (-(v n (u,t) 2/(2*v n (u,t) 0))*y n u t-
          (v n (u,t) 3*v n (u,t) 6+3*v n (u,t) 1*v n (u,t) 7+
            v n (u,t) 4*v n (u,t) 5)/(2*v n (u,t) 0)) (Icc 0 (H n u)) t) →
    (∀ n u, u ∈ U n → ∀ t ∈ Icc 0 (H n u),
      HasDerivWithinAt (w n u)
        (-(y n u t*v n (u,t) 6+v n (u,t) 5*v n (u,t) 7)+Λ/2*v n (u,t) 8)
        (Icc 0 (H n u)) t) →
    (∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ z ∈ U n, |u-z| < d →
      |y n u 0-y n z 0| ≤ ε ∧ |w n u 0-w n z 0| ≤ ε) →
    ∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ p ∈ S n, ∀ q ∈ S n, dist p q < d →
      |y n p.1 p.2-y n q.1 q.2| < ε ∧ |w n p.1 p.2-w n q.1 q.2| < ε := by
  intro S hv hLip hsize hode hwode hinit
  let α := fun n u t => -(v n (u,t) 2/(2*v n (u,t) 0))
  let β := fun n u t => -(v n (u,t) 3*v n (u,t) 6+
    3*v n (u,t) 1*v n (u,t) 7+v n (u,t) 4*v n (u,t) 5)/(2*v n (u,t) 0)
  have hy n u (hu : u ∈ U n) t (ht : t ∈ Icc 0 (H n u)) :=
    (hsize n (u,t) ⟨hu,ht⟩).1
  have hcoord (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S n) (i : Fin 9) : |v n p i| ≤ C :=
    (norm_le_pi_norm (v n p) i).trans (hv n p hp).1
  have hbounds (n : ℕ) (u : ℝ) (hu : u ∈ U n) (t : ℝ) (ht : t ∈ Icc 0 (H n u)) :
      |α n u t| ≤ C/(2*ρ) ∧ |β n u t| ≤ 5*C^2/(2*ρ) := by
    have hp : (u,t) ∈ S n := ⟨hu,ht⟩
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
  let K : Set (Fin 9 → ℝ) := Metric.closedBall 0 C ∩ {z | ρ ≤ z 0}
  have hK : IsCompact K := (isCompact_closedBall (0 : Fin 9 → ℝ) C).inter_right
    (isClosed_le continuous_const (continuous_apply 0))
  have hmem (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S n) : v n p ∈ K :=
    ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using (hv n p hp).1,(hv n p hp).2⟩
  let A : (Fin 9 → ℝ) → ℝ := fun z => -(z 2/(2*z 0))
  let Bsc : (Fin 9 → ℝ) → ℝ := fun z => -(z 3*z 6+3*z 1*z 7+z 4*z 5)/(2*z 0)
  have hden : ∀ z ∈ K, 2*z 0 ≠ 0 := fun z hz =>
    ne_of_gt (mul_pos (by norm_num) (hρ.trans_le hz.2))
  have hA : ContinuousOn A K :=
    ((continuousOn_apply 2 K).div (continuousOn_const.mul (continuousOn_apply 0 K)) hden).neg
  have hBsc : ContinuousOn Bsc K := by
    dsimp [Bsc]
    exact (((((continuousOn_apply 3 K).mul (continuousOn_apply 6 K)).add
      ((continuousOn_const.mul (continuousOn_apply 1 K)).mul (continuousOn_apply 7 K))).add
      ((continuousOn_apply 4 K).mul (continuousOn_apply 5 K))).neg).div
      (continuousOn_const.mul (continuousOn_apply 0 K)) hden
  have hye := bnc0907_transport_modulus_moving_lengths (by positivity : 0 ≤ C/(2*ρ))
    hM (by positivity : 0 ≤ 5*C^2/(2*ρ)) hH
    (by simpa only [α,β,sub_eq_add_neg,neg_div] using hode)
    (fun n u hu t ht => ⟨(hbounds n u hu t ht).1,(hbounds n u hu t ht).2,hy n u hu t ht⟩)
    (by
      intro ε hε
      obtain ⟨d₀,hd₀,hi⟩ := hinit ε hε
      obtain ⟨s,hs,hcoef⟩ := Metric.uniformContinuousOn_iff.mp
        (hK.uniformContinuousOn_of_continuous (hA.prodMk hBsc)) ε hε
      refine ⟨min d₀ (s/(L+1)),lt_min hd₀ (by positivity),?_⟩
      filter_upwards [hi] with n hn u hu z hz huz
      refine ⟨(hn u hu z hz (huz.trans_le (min_le_left _ _))).1,?_⟩
      intro t ht
      have hp : (u,t) ∈ S n := ⟨hu,ht.1,ht.2.trans (min_le_left _ _)⟩
      have hq : (z,t) ∈ S n := ⟨hz,ht.1,ht.2.trans (min_le_right _ _)⟩
      have hd : dist (u,t) (z,t) < s/(L+1) := by
        simpa [Prod.dist_eq,Real.dist_eq] using huz.trans_le (min_le_right _ _)
      have hl := (lt_div_iff₀ (by positivity : 0 < L+1)).mp hd
      have hh := hcoef (v n (u,t)) (hmem n _ hp) (v n (z,t)) (hmem n _ hq)
        (lt_of_le_of_lt (hLip n _ _ hp hq) (by linarith [dist_nonneg (x := (u,t)) (y := (z,t))]))
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hh
      exact ⟨hh.1.le,hh.2.le⟩)
  let K' : Set ((Fin 9 → ℝ) × ℝ) := Metric.closedBall 0 C ×ˢ Icc (-M) M
  have hK' : IsCompact K' := (isCompact_closedBall (0 : Fin 9 → ℝ) C).prod isCompact_Icc
  let F : ((Fin 9 → ℝ) × ℝ) → ℝ := fun z => -(z.2*z.1 6+z.1 5*z.1 7)+Λ/2*z.1 8
  have hF : ContinuousOn F K' := by fun_prop
  let input := fun n (p : ℝ × ℝ) => (v n p,y n p.1 p.2)
  have hinput (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S n) : input n p ∈ K' :=
    ⟨(hmem n p hp).1,abs_le.mp (hsize n p hp).1⟩
  let B := M*C+C^2+|Λ|/2*C
  have hforceBound (n : ℕ) (u : ℝ) (hu : u ∈ U n) (t : ℝ) (ht : t ∈ Icc 0 (H n u)) :
      |F (v n (u,t),y n u t)| ≤ B := by
    have hp : (u,t) ∈ S n := ⟨hu,ht⟩
    calc
      _ ≤ |y n u t| * |v n (u,t) 6|+|v n (u,t) 5| * |v n (u,t) 7|+
          |Λ|/2*|v n (u,t) 8| := by
            dsimp only [F]
            grw [abs_add_le,abs_neg,abs_add_le]
            norm_num [abs_mul,abs_div]
      _ ≤ M*C+C*C+|Λ|/2*C := by gcongr <;> first | exact hy n u hu t ht | exact hcoord n (u,t) hp _
      _ = B := by dsimp [B]; ring
  have hwe := bnc0907_transport_modulus_moving_lengths (K := 0) (α := fun _ _ _ => 0) le_rfl hM
    (show 0 ≤ B by dsimp [B]; positivity) hH
    (by simpa only [zero_mul,zero_add,input,F] using hwode)
    (fun n u hu t ht => ⟨by simp,hforceBound n u hu t ht,(hsize n (u,t) ⟨hu,ht⟩).2⟩)
    (by
      intro ε hε
      obtain ⟨d₀,hd₀,hi⟩ := hinit ε hε
      obtain ⟨s,hs,hforce⟩ := Metric.uniformContinuousOn_iff.mp
        (hK'.uniformContinuousOn_of_continuous hF) ε hε
      obtain ⟨d₁,hd₁,hy₁⟩ := hye s hs
      refine ⟨min d₀ (min d₁ (s/(L+1))),lt_min hd₀ (lt_min hd₁ (by positivity)),?_⟩
      filter_upwards [hi,hy₁] with n hn hny u hu z hz huz
      refine ⟨(hn u hu z hz (huz.trans_le (min_le_left _ _))).2,?_⟩
      intro t ht
      have hp : (u,t) ∈ S n := ⟨hu,ht.1,ht.2.trans (min_le_left _ _)⟩
      have hq : (z,t) ∈ S n := ⟨hz,ht.1,ht.2.trans (min_le_right _ _)⟩
      have hd : dist (u,t) (z,t) < min d₁ (s/(L+1)) := by
        simpa [Prod.dist_eq,Real.dist_eq] using huz.trans_le (min_le_right _ _)
      have hh := (lt_div_iff₀ (by positivity : 0 < L+1)).mp
        (hd.trans_le (min_le_right _ _))
      refine ⟨by simp [hε.le],?_⟩
      apply le_of_lt
      change dist (F (input n (u,t))) (F (input n (z,t))) < ε
      apply hforce _ (hinput n _ hp) _ (hinput n _ hq)
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨lt_of_le_of_lt (hLip n _ _ hp hq)
        (by linarith [dist_nonneg (x := (u,t)) (y := (z,t))]),
        by simpa only [input,Real.dist_eq] using (hny (u,t) (z,t) hp.1 hq.1 hp.2 hq.2
          (hd.trans_le (min_le_left _ _)))⟩)
  intro ε hε
  obtain ⟨d₁,hd₁,hy₂⟩ := hye ε hε
  obtain ⟨d₂,hd₂,hw₂⟩ := hwe ε hε
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  filter_upwards [hy₂,hw₂] with n hn hm p hp q hq hd
  exact ⟨hn p q hp.1 hq.1 hp.2 hq.2 (hd.trans_le (min_le_left _ _)),
    hm p q hp.1 hq.1 hp.2 hq.2 (hd.trans_le (min_le_right _ _))⟩

end CriticalCollapse.BnChainD
