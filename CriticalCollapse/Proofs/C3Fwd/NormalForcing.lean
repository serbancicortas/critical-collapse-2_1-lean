module

public import CriticalCollapse.Proofs.C3Fwd.DifferenceForcing
public import CriticalCollapse.Proofs.Fb241.Slices

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, DF on the actual source fields
(P52-GAPS L200–204): differentiate the source definition of the forcing
and estimate every term. The finite Leibniz identity, normal/slice
identifications and mixed commutations are proved internally. -/
theorem p53gDpre_forcing_normal {k : ℕ} {D : Set (ℝ × ℝ)}
    {rδ rε φε : ℝ × ℝ → ℝ} {J : Set ℝ} {u V x ε χ w η A B : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hrδ : ContDiffOn ℝ (k+1:ℕ) rδ D) (hrε : ContDiffOn ℝ (k+1:ℕ) rε D)
    (hφ : ContDiffOn ℝ k φε D)
    (hpδ : ∀ p ∈ D, 0 < rδ p) (hpε : ∀ p ∈ D, 0 < rε p)
    (hJ : UniqueDiffOn ℝ J) (htrace : ∀ v ∈ J, (u,v) ∈ D) (hV : V ∈ J)
    (hx : 0 < x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) (hV0 : 0 ≤ V)
    (hφb : ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j+1] φε) (u,V)| ≤ A*x^(((j:ℝ)+1)*w))
    (hub : ∀ j : ℕ, j+1 ≤ k →
      |partialU D ((partialV D)^[j] φε) (u,V)| ≤ A*x^((j:ℝ)*w-1))
    (hda : ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] (fun p => partialU D rε p/rε p-partialU D rδ p/rδ p)) (u,V)| ≤
        B*ε^χ*V*x^((j:ℝ)*w-1+η))
    (hdb : ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] (fun p => partialV D rε p/rε p-partialV D rδ p/rδ p)) (u,V)| ≤
        B*ε^χ*V*x^(((j:ℝ)+1)*w+η)) :
    ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) (u,V)| ≤
        (2:ℝ)^k*A*B*ε^χ*V*x^(((i:ℝ)+1)*w+η-1) := by
  intro i hi
  let a := fun p => partialU D rε p/rε p-partialU D rδ p/rδ p
  let b := fun p => partialV D rε p/rε p-partialV D rδ p/rδ p
  have hquot (r : ℝ × ℝ → ℝ) (hr : ContDiffOn ℝ (k+1:ℕ) r D)
      (hp : ∀ p ∈ D, 0 < r p) :
      ContDiffOn ℝ k (fun p => partialU D r p/r p) D ∧
      ContDiffOn ℝ k (fun p => partialV D r p/r p) D := by
    exact ⟨(Calc.contDiffOn_partialU hD hr).div (hr.of_le (by exact_mod_cast Nat.le_succ k))
      (fun p h => (hp p h).ne'),
      (Calc.contDiffOn_partialV hD hr).div (hr.of_le (by exact_mod_cast Nat.le_succ k))
        (fun p h => (hp p h).ne')⟩
  have ha : ContDiffOn ℝ i a D :=
    ((hquot rε hrε hpε).1.sub (hquot rδ hrδ hpδ).1).of_le
      (by exact_mod_cast (show i ≤ k by omega))
  have hb : ContDiffOn ℝ i b D :=
    ((hquot rε hrε hpε).2.sub (hquot rδ hrδ hpδ).2).of_le
      (by exact_mod_cast (show i ≤ k by omega))
  have hvφ : ContDiffOn ℝ i (partialV D φε) D :=
    Calc.contDiffOn_partialV hD (hφ.of_le (by exact_mod_cast hi))
  have huφ : ContDiffOn ℝ i (partialU D φε) D :=
    Calc.contDiffOn_partialU hD (hφ.of_le (by exact_mod_cast hi))
  have hF : ContDiffOn ℝ i (Cm232.differenceForcing D rδ rε φε) D :=
    (hvφ.mul ha).add (huφ.mul hb)
  let phi := fun j => ((partialV D)^[j+1] φε) (u,V)
  let du := fun j => partialU D ((partialV D)^[j] φε) (u,V)
  let da := fun j => ((partialV D)^[j] a) (u,V)
  let db := fun j => ((partialV D)^[j] b) (u,V)
  have trace (j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ j f D) :=
    Bt233.iterate_partialV_trace hJ hD htrace j hf V hV
  have hs (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ i f D) :
      ContDiffOn ℝ i (fun v => f (u,v)) J :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have heq : ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) (u,V) =
      ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (phi (i-j)*da j+du (i-j)*db j) := by
    rw [trace i _ hF]
    have hadd : iteratedDerivWithin i
        ((fun v => partialV D φε (u,v)*a (u,v))+(fun v => partialU D φε (u,v)*b (u,v))) J V =
        iteratedDerivWithin i (fun v => partialV D φε (u,v)*a (u,v)) J V+
          iteratedDerivWithin i (fun v => partialU D φε (u,v)*b (u,v)) J V :=
      iteratedDerivWithin_add hV hJ (((hs _ hvφ).mul (hs _ ha)) V hV)
        (((hs _ huφ).mul (hs _ hb)) V hV)
    change iteratedDerivWithin i
      ((fun v => partialV D φε (u,v)*a (u,v))+(fun v => partialU D φε (u,v)*b (u,v))) J V = _
    rw [hadd]
    have hm₁ : iteratedDerivWithin i (fun v => partialV D φε (u,v)*a (u,v)) J V =
        ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
          iteratedDerivWithin j (fun v => a (u,v)) J V*
          iteratedDerivWithin (i-j) (fun v => partialV D φε (u,v)) J V := by
      simpa only [Pi.mul_def,mul_comm] using iteratedDerivWithin_mul hV hJ ((hs _ ha) V hV) ((hs _ hvφ) V hV)
    have hm₂ : iteratedDerivWithin i (fun v => partialU D φε (u,v)*b (u,v)) J V =
        ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
          iteratedDerivWithin j (fun v => b (u,v)) J V*
          iteratedDerivWithin (i-j) (fun v => partialU D φε (u,v)) J V := by
      simpa only [Pi.mul_def,mul_comm] using iteratedDerivWithin_mul hV hJ ((hs _ hb) V hV) ((hs _ huφ) V hV)
    rw [hm₁,hm₂,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [← trace j a (ha.of_le (by exact_mod_cast hji)),
      ← trace j b (hb.of_le (by exact_mod_cast hji)),
      ← trace (i-j) (partialV D φε) (hvφ.of_le (by exact_mod_cast Nat.sub_le i j)),
      ← trace (i-j) (partialU D φε) (huφ.of_le (by exact_mod_cast Nat.sub_le i j))]
    rw [← Function.iterate_succ_apply,
      Calc.iterate_partialV_partialU_comm hD hcl (i-j)
        (hφ.of_le (by exact_mod_cast (show i-j+1 ≤ k by omega))) (htrace V hV)]
    dsimp only [phi,du,da,db]
    ring
  have hh := p53gDpre_forcing_leibniz i phi du da db hx hA
    (fun j hj => hφb j (by omega)) (fun j hj => hub j (by omega))
    (fun j hj => hda j (by omega)) (fun j hj => hdb j (by omega)) heq
  exact hh.trans (by gcongr <;> first | exact hV0 | norm_num)

end CriticalCollapse.C3Fwd
