module

public import CriticalCollapse.Proofs.C3Fwd.DifferenceForcing
public import CriticalCollapse.Proofs.Fb241.Slices

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, DF coefficient differences (P52-GAPS L200–203):
the relative radius and tangential-radius differences give every actual
normal jet of the two wave coefficients. All slice identifications and
the logarithmic derivative identity are proved in this theorem. -/
theorem p53gDpre_normal_coefficient_differences (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D → D ⊆ closure (interior D) →
      ∀ rδ rε : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (k+1:ℕ) rδ D → ContDiffOn ℝ (k+1:ℕ) rε D →
      (∀ p ∈ D, 0 < rδ p) → (∀ p ∈ D, 0 < rε p) →
      ∀ (J : Set ℝ), UniqueDiffOn ℝ J → ∀ u V x t ρ : ℝ,
      (∀ v ∈ J, (u,v) ∈ D) → V ∈ J → 0 < x → 0 < t → 0 ≤ ρ →
      x/4 ≤ rδ (u,V) → x/4 ≤ rε (u,V) →
      (∀ j ≤ k, |((partialV D)^[j] rδ) (u,V)| ≤ C*x*t^j) →
      (∀ j ≤ k, |((partialV D)^[j] rε) (u,V)| ≤ C*x*t^j) →
      (∀ j ≤ k, |((partialV D)^[j] rδ) (u,V)-((partialV D)^[j] rε) (u,V)| ≤ C*ρ*x*t^j) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] rδ) (u,V)| ≤ C*t^j) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] rε) (u,V)| ≤ C*t^j) →
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] rδ) (u,V)-partialU D ((partialV D)^[j] rε) (u,V)| ≤ C*ρ*t^j) →
      (∀ j ≤ k-1,
        |((partialV D)^[j] (fun p => partialU D rε p/rε p-partialU D rδ p/rδ p)) (u,V)| ≤
          (K/x)*ρ*t^j) ∧
      (∀ j : ℕ, j+1 ≤ k →
        |((partialV D)^[j] (fun p => partialV D rε p/rε p-partialV D rδ p/rδ p)) (u,V)| ≤
          K*ρ*t^(j+1)) := by
  obtain ⟨K,hK,hbound⟩ := p53gDpre_log_radius_differences k C hC
  refine ⟨K,hK,?_⟩
  intro D hD hcl rδ rε hrδ hrε hpδ hpε J hJ u V x t ρ htrace hV hx ht hρ
    hloδ hloε hrbδ hrbε hdR hubδ hubε hdU
  have rs (r : ℝ × ℝ → ℝ) (hr : ContDiffOn ℝ (k+1:ℕ) r D) :
      ContDiffOn ℝ k (fun v => r (u,v)) J :=
    (hr.of_le (by exact_mod_cast Nat.le_succ k)).comp
      (contDiffOn_const.prodMk contDiffOn_id) htrace
  have us (r : ℝ × ℝ → ℝ) (hr : ContDiffOn ℝ (k+1:ℕ) r D) :
      ContDiffOn ℝ (k-1:ℕ) (fun v => partialU D r (u,v)) J :=
    ((Calc.contDiffOn_partialU hD hr).of_le (by exact_mod_cast Nat.sub_le k 1)).comp
      (contDiffOn_const.prodMk contDiffOn_id) htrace
  have trace (r : ℝ × ℝ → ℝ) (hr : ContDiffOn ℝ (k+1:ℕ) r D) (j : ℕ) (hj : j ≤ k) :=
    Bt233.iterate_partialV_trace hJ hD htrace j
      (hr.of_le (by exact_mod_cast (hj.trans (Nat.le_succ k)))) V hV
  have mix (r : ℝ × ℝ → ℝ) (hr : ContDiffOn ℝ (k+1:ℕ) r D) (j : ℕ) (hj : j ≤ k) :=
    Fb241.p52gLr_mixed_radius_slice hD hcl hr hJ htrace hV hj
  have hh := hbound J J hJ hJ (fun v => rδ (u,v)) (fun v => rε (u,v))
    (fun v => partialU D rδ (u,v)) (fun v => partialU D rε (u,v))
    (rs rδ hrδ) (rs rε hrε) (us rδ hrδ) (us rε hrε)
    (fun v hv => (hpδ (u,v) (htrace v hv)).ne') (fun v hv => (hpε (u,v) (htrace v hv)).ne')
    V V x t ρ hV hV hx ht hρ hloδ hloε
    (by intro j hj; rw [← trace rδ hrδ j hj]; exact hrbδ j hj)
    (by intro j hj; rw [← trace rε hrε j hj]; exact hrbε j hj)
    (by intro j hj; rw [← trace rδ hrδ j hj,← trace rε hrε j hj]; exact hdR j hj)
    (by intro j hj; rw [mix rδ hrδ j (hj.trans (Nat.sub_le k 1))]; exact hubδ j hj)
    (by intro j hj; rw [mix rε hrε j (hj.trans (Nat.sub_le k 1))]; exact hubε j hj)
    (by intro j hj; rw [mix rδ hrδ j (hj.trans (Nat.sub_le k 1)),
      mix rε hrε j (hj.trans (Nat.sub_le k 1))]; exact hdU j hj)
  have quotient (r : ℝ × ℝ → ℝ) (hr : ContDiffOn ℝ (k+1:ℕ) r D)
      (hp : ∀ p ∈ D, 0 < r p) :
      ContDiffOn ℝ k (fun p => partialU D r p/r p) D ∧
      ContDiffOn ℝ k (fun p => partialV D r p/r p) D := by
    exact ⟨(Calc.contDiffOn_partialU hD hr).div (hr.of_le (by exact_mod_cast Nat.le_succ k))
      (fun p h => (hp p h).ne'),
      (Calc.contDiffOn_partialV hD hr).div (hr.of_le (by exact_mod_cast Nat.le_succ k))
        (fun p h => (hp p h).ne')⟩
  have hqδ := quotient rδ hrδ hpδ
  have hqε := quotient rε hrε hpε
  constructor
  · intro j hj
    rw [Cm232.normal_sub hD j
      (hqε.1.of_le (by exact_mod_cast (hj.trans (Nat.sub_le k 1))))
      (hqδ.1.of_le (by exact_mod_cast (hj.trans (Nat.sub_le k 1)))) (htrace V hV)]
    dsimp only
    rw [Bt233.iterate_partialV_trace hJ hD htrace j
      (hqε.1.of_le (by exact_mod_cast (hj.trans (Nat.sub_le k 1)))) V hV,
      Bt233.iterate_partialV_trace hJ hD htrace j
        (hqδ.1.of_le (by exact_mod_cast (hj.trans (Nat.sub_le k 1)))) V hV,abs_sub_comm]
    exact hh.2 j hj
  · intro j hj
    have log (r : ℝ × ℝ → ℝ) (hr : ContDiffOn ℝ (k+1:ℕ) r D)
        (hp : ∀ p ∈ D, 0 < r p) :
        iteratedDerivWithin j (fun v => partialV D r (u,v)/r (u,v)) J V =
          iteratedDerivWithin (j+1) (fun v => Real.log (r (u,v))) J V := by
      have hlog := hr.log (fun p h => (hp p h).ne')
      have he : EqOn (fun p => partialV D r p/r p) (partialV D (fun p => Real.log (r p))) D := by
        intro p h
        exact (Cm232.log_coefficients hD
          (hr.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hp h).2.symm
      rw [← Bt233.iterate_partialV_trace hJ hD htrace j
        (((quotient r hr hp).2).of_le (by exact_mod_cast (show j ≤ k by omega))) V hV,
        Calc.iterate_partialV_congr j he (htrace V hV),
        ← Function.iterate_succ_apply,
        Bt233.iterate_partialV_trace hJ hD htrace (j+1)
          (hlog.of_le (by exact_mod_cast (show j+1 ≤ k+1 by omega))) V hV]
    rw [Cm232.normal_sub hD j
      (hqε.2.of_le (by exact_mod_cast (show j ≤ k by omega)))
      (hqδ.2.of_le (by exact_mod_cast (show j ≤ k by omega))) (htrace V hV)]
    dsimp only
    rw [Bt233.iterate_partialV_trace hJ hD htrace j
      (hqε.2.of_le (by exact_mod_cast (show j ≤ k by omega))) V hV,
      Bt233.iterate_partialV_trace hJ hD htrace j
        (hqδ.2.of_le (by exact_mod_cast (show j ≤ k by omega))) V hV,
      log rε hrε hpε,log rδ hrδ hpδ,abs_sub_comm]
    exact hh.1 (j+1) (by omega) hj

end CriticalCollapse.C3Fwd
