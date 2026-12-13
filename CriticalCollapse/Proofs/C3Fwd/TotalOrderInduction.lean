module

public import CriticalCollapse.Proofs.C3Fwd.BaseRadiusError

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 Ode4

/-- P53G-CONV (P52-GAPS L260–266), the full finite induction against
a classical reference. Only first joint errors and known normal errors
are inputs; all higher joint errors and the extra radius order follow.
The coefficient is fixed before the approximate fields and error size. -/
theorem p53gConv_total_order_induction (m : ℕ) (hm : 1 ≤ m)
    (Λ r₀ C : ℝ) (hr₀ : 0 < r₀) (hC : 1 ≤ C) :
    ∃ K ≥ 1, ∀ {k : ℕ} {a b T : ℝ} {Ω r φ Ω₀ s ψ : ℝ × ℝ → ℝ},
    2 ≤ k → m ≤ k → a < b → 0 < T → T ≤ 1 →
    let D := Icc a b ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ → IsDoubleNullSolution k Λ D Ω₀ s ψ →
    (∀ p ∈ D, r₀ ≤ r p) → (∀ p ∈ D, r₀ ≤ s p) →
    (∀ u ∈ Icc a b, Ω (u,0)=Ω₀ (u,0) ∧ φ (u,0)=ψ (u,0)) →
    JetDist (m+1) D s (fun _ => 0) C → JetDist m D ψ (fun _ => 0) C →
    JetDist m D (fun p => Real.log (Ω₀ p)) (fun _ => 0) C →
    JetDist (m-1) D (bn08PhiSource D s ψ) (fun _ => 0) C →
    ∀ ρ ∈ Icc 0 1,
    JetDist 1 D r s (C*ρ) → JetDist 1 D φ ψ (C*ρ) →
    JetDist 1 D (fun p => Real.log (Ω p)) (fun p => Real.log (Ω₀ p)) (C*ρ) →
    (∀ j ≤ m, ∀ p ∈ D,
      |((partialV D)^[j] φ) p-((partialV D)^[j] ψ) p| ≤ C*ρ ∧
      |((partialV D)^[j] (fun q => Real.log (Ω q))) p-
        ((partialV D)^[j] (fun q => Real.log (Ω₀ q))) p| ≤ C*ρ) →
    JetDist m D φ ψ (K*ρ) ∧
    JetDist m D (fun p => Real.log (Ω p)) (fun p => Real.log (Ω₀ p)) (K*ρ) ∧
    JetDist (m+1) D r s (K*ρ) := by
  induction m,hm using Nat.le_induction with
  | base =>
    let B := 1+2*C
    have hB : 0 ≤ B := by dsimp [B]; linarith
    have hCB : C ≤ B := by dsimp [B]; linarith
    obtain ⟨K,hK,hbase⟩ := p53gConv_base_radius_error Λ r₀ B hr₀ hB
    refine ⟨K+C,by linarith,?_⟩
    intro k a b T Ω r φ Ω₀ s ψ hk hmk hab hT hT1 D hs ht hr hsrad hedge bs bq bm bF ρ hρ dr dp dl hnrm
    have approx {f g : ℝ × ℝ → ℝ} (d : JetDist 1 D f g (C*ρ))
        (b : JetDist 1 D g (fun _ => 0) C) : JetDist 1 D f (fun _ => 0) B :=
      (d.trans b).mono (by dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_left hρ.2 (show 0 ≤ C by linarith)])
    have widen {j : ℕ} {f g : ℝ × ℝ → ℝ} (d : JetDist j D f g (C*ρ)) :=
      d.mono (mul_le_mul_of_nonneg_right hCB hρ.1)
    have hr2 := hbase hk hab hT hs ht hr hsrad
      (approx dr bs.lower) (bs.lower.mono hCB) (approx dp bq) (bq.mono hCB)
      (approx dl bm) (bm.mono hCB) ρ hρ.1 (widen dr) (widen dp) (widen dl)
    exact ⟨dp.mono (mul_le_mul_of_nonneg_right (by linarith) hρ.1),
      dl.mono (mul_le_mul_of_nonneg_right (by linarith) hρ.1),
      hr2.mono (mul_le_mul_of_nonneg_right (by linarith) hρ.1)⟩
  | succ m hm ih =>
    obtain ⟨A,hA,hprev⟩ := ih
    let B := 1+C+A
    have hB : 1 ≤ B := by dsimp [B]; linarith
    have hCB : C ≤ B := by dsimp [B]; linarith
    have hAB : A ≤ B := by dsimp [B]; linarith
    obtain ⟨K,hK,hnext⟩ := p53gConv_total_order_step m Λ r₀ B hm hr₀ hB
    refine ⟨K,hK,?_⟩
    intro k a b T Ω r φ Ω₀ s ψ hk hmk hab hT hT1 D hs ht hr hsrad hedge bs bq bm bF ρ hρ dr dp dl hnrm
    have low {j N : ℕ} {f : ℝ × ℝ → ℝ} (hj : j ≤ N)
        (b : JetDist N D f (fun _ => 0) C) := p53gConv_jet_order_le hj b
    have hh := hprev hk (by omega) hab hT hT1 hs ht hr hsrad hedge
      bs.lower bq.lower bm.lower (low (by omega) bF) ρ hρ dr dp dl
      (fun j hj => hnrm j (by omega))
    have approx {j : ℕ} {f g : ℝ × ℝ → ℝ} (d : JetDist j D f g (A*ρ))
        (b : JetDist j D g (fun _ => 0) C) : JetDist j D f (fun _ => 0) B :=
      (d.trans b).mono (by dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_left hρ.2 (by linarith : 0 ≤ A)])
    have widen {j : ℕ} {f g : ℝ × ℝ → ℝ} (d : JetDist j D f g (A*ρ)) :=
      d.mono (mul_le_mul_of_nonneg_right hAB hρ.1)
    exact hnext k a b T hab hT hT1 hmk Ω r φ Ω₀ s ψ hs ht hr hsrad hedge
      (approx hh.2.2 bs.lower) (bs.lower.mono hCB)
      (approx hh.1 bq.lower) (bq.mono hCB)
      (approx hh.2.1 bm.lower) (bm.mono hCB)
      ((low (by omega) bF).mono hCB) ρ hρ
      (widen hh.2.2) (widen hh.1) (widen hh.2.1)
      (fun p hp => ⟨((hnrm (m+1) (by omega) p hp).1).trans
        (mul_le_mul_of_nonneg_right hCB hρ.1),
        ((hnrm (m+1) (by omega) p hp).2).trans
        (mul_le_mul_of_nonneg_right hCB hρ.1)⟩)

end CriticalCollapse.C3Fwd
