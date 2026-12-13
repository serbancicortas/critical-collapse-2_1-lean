module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CurveExact

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set Filter Topology Asymptotics

/-- Exact power identities behind both Theta comparisons in arXiv v1 L.1864.
The same positive coefficient expresses the comparison weight and the
small rational-function argument of the fixed-u third Garfinkle jet. -/
theorem matching_curve_weights (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ d > 0, ∀ V < 0,
      (|V|^((n:ℝ)-3)*|uCurve c Λ (-|V|^(2*n))|^(-1/2:ℝ) =
        d*|V|^((n:ℝ)-3-2*(n:ℝ)^2/(6*n-1))) ∧
      (|V|^n/Real.sqrt |uCurve c Λ (-|V|^(2*n))| =
        d*|V|^((n:ℝ)-2*(n:ℝ)^2/(6*n-1))) := by
  obtain ⟨k,hk,Hk⟩ := matching_curve_exact n hn Λ hΛ
  let beta := (6*(n:ℝ)-1)/(4*(n:ℝ)^2)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hbeta : 0 < beta := by dsimp [beta]; exact div_pos (by linarith) (by positivity)
  let a := 1/(2*beta)
  have ha : a=2*(n:ℝ)^2/(6*n-1) := by dsimp [a,beta]; field_simp; ring
  let d := k^a
  refine ⟨d,Real.rpow_pos_of_pos hk _,?_⟩
  intro V hV
  let m := |uCurve c Λ (-|V|^(2*n))|
  obtain ⟨hm,hcurve⟩ := Hk c hc V hV
  have hy : 0 < |V| := abs_pos.mpr hV.ne
  have he : |V|^(-a)=k^(-a)*m^(-1/2:ℝ) := by
    rw [hcurve,Real.mul_rpow hk.le (Real.rpow_nonneg hm.le _),← Real.rpow_mul hm.le]
    congr 2
    dsimp [a,beta]
    field_simp [show 6*(n:ℝ)-1 ≠ 0 by linarith]
  have hka : k^a*k^(-a)=1 := by rw [← Real.rpow_add hk]; norm_num
  have hi : m^(-1/2:ℝ)=d*|V|^(-a) := by
    rw [he]
    change _=k^a*(k^(-a)*m^(-1/2:ℝ))
    rw [← mul_assoc,hka,one_mul]
  constructor
  · change |V|^((n:ℝ)-3)*m^(-1/2:ℝ)=_
    rw [hi]
    calc
      _ = d*(|V|^((n:ℝ)-3)*|V|^(-a)) := by ring
      _ = _ := by rw [← Real.rpow_add hy,ha]; congr 2 <;> ring
  · change |V|^n/Real.sqrt m=_
    have hs : m^(-1/2:ℝ)=(Real.sqrt m)⁻¹ := by
      rw [show (-1/2:ℝ)= -(1/2:ℝ) by norm_num,Real.rpow_neg hm.le,← Real.sqrt_eq_rpow]
    rw [div_eq_mul_inv,← hs,hi,← Real.rpow_natCast |V| n]
    calc
      _ = d*(|V|^(n:ℝ)*|V|^(-a)) := by ring
      _ = _ := by rw [← Real.rpow_add hy,ha]; congr 2 <;> ring

/-- The small argument |V|^n/sqrt|u_C| tends to zero, including n=4,
as needed for the exact third-jet ratio in arXiv v1 L.1864. -/
theorem matching_curve_small_argument (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    Tendsto (fun V : ℝ => |V|^n/Real.sqrt |uCurve c Λ (-|V|^(2*n))|)
      (𝓝[<] 0) (𝓝 0) := by
  obtain ⟨d,_,Hd⟩ := matching_curve_weights n hn Λ hΛ c hc
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-2*(n:ℝ)^2/(6*n-1) := by
    rw [sub_pos,div_lt_iff₀ (by linarith : 0 < 6*(n:ℝ)-1)]
    nlinarith
  have hpow : Tendsto (fun V : ℝ => d*|V|^((n:ℝ)-2*(n:ℝ)^2/(6*n-1)))
      (𝓝[<] 0) (𝓝 0) := by
    have H := ((Real.continuous_rpow_const hp.le).comp continuous_abs).tendsto 0
    simpa only [Function.comp_def,abs_zero,Real.zero_rpow hp.ne',mul_zero] using
      (H.mono_left nhdsWithin_le_nhds).const_mul d
  apply hpow.congr'
  filter_upwards [self_mem_nhdsWithin] with V hV
  exact (Hd V hV).2.symm

end CriticalCollapse.B0ChainARecovery.Prio3
