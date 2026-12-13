module

public import CriticalCollapse.Proofs.LocexLean.JetCalculus

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Finset Loc4 Loc4b

/-- Graph node LOCEX-JET: the finite-order
Leibniz rule with the scalar factor indexed as in arXiv v1 L.910. -/
theorem locexJet_product_rule {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    (partialU D)^[n] (fun q => f q * g q) p =
      ∑ i ∈ range (n+1), (n.choose i : ℝ) *
        ((partialU D)^[n-i] f p * (partialU D)^[i] g p) := by
  have hc : EqOn (fun q => f q*g q) (fun q => g q*f q) D := fun q _ => mul_comm _ _
  rw [iterU_congr n hc hp]
  have he := iterate_dirD_mul (e := (1,0)) hD n hg hf hp
  simp only [← partialU_eq_dirD, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  rw [he]
  exact sum_congr rfl fun i _ => by ring

/-- Graph node LOCEX-JET: differentiating the
multiplied scalar equation n times gives the finite Leibniz identity. This helper
keeps the four product sums separate before the centre's leading terms are isolated. -/
theorem locexJet_scalar_differentiated {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) (n : ℕ)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (n+1 : ℕ) r D) (hφ : ContDiffOn ℝ (n+2 : ℕ) φ D)
    (heq : ∀ p ∈ D, r p * partialU D (partialU D φ) p + partialU D r p * partialU D φ p =
      r p * partialV D (partialV D φ) p + partialV D r p * partialV D φ p) :
    ∀ p ∈ D,
      (∑ i ∈ range (n+1), (n.choose i : ℝ) *
        ((partialU D)^[n-i] r p *
          ((partialU D)^[i+2] φ p - partialV D (partialV D ((partialU D)^[i] φ)) p) +
        (partialU D)^[n+1-i] r p * (partialU D)^[i+1] φ p -
        partialV D ((partialU D)^[n-i] r) p * partialV D ((partialU D)^[i] φ) p)) = 0 := by
  have hrn : ContDiffOn ℝ n r D := hr.of_le (by exact_mod_cast Nat.le_succ n)
  have hφn : ContDiffOn ℝ n φ D := hφ.of_le (by exact_mod_cast (by omega : n ≤ n+2))
  have hru : ContDiffOn ℝ n (partialU D r) D := contDiffOn_dirD (e := (1,0)) hD hr
  have hrv : ContDiffOn ℝ n (partialV D r) D := contDiffOn_dirD (e := (0,1)) hD hr
  have hφu1 : ContDiffOn ℝ (n+1 : ℕ) (partialU D φ) D := contDiffOn_dirD (e := (1,0)) hD hφ
  have hφv1 : ContDiffOn ℝ (n+1 : ℕ) (partialV D φ) D := contDiffOn_dirD (e := (0,1)) hD hφ
  have hφu : ContDiffOn ℝ n (partialU D φ) D := hφu1.of_le (by exact_mod_cast Nat.le_succ n)
  have hφv : ContDiffOn ℝ n (partialV D φ) D := hφv1.of_le (by exact_mod_cast Nat.le_succ n)
  have hφuu : ContDiffOn ℝ n (partialU D (partialU D φ)) D := contDiffOn_dirD (e := (1,0)) hD hφu1
  have hφvv : ContDiffOn ℝ n (partialV D (partialV D φ)) D := contDiffOn_dirD (e := (0,1)) hD hφv1
  intro p hp
  have he := iterU_congr n heq hp
  have ha := iterate_dirD_add (e := (1,0)) hD n (hrn.mul hφuu) (hru.mul hφu) hp
  have hb := iterate_dirD_add (e := (1,0)) hD n (hrn.mul hφvv) (hrv.mul hφv) hp
  simp only [← partialU_eq_dirD] at ha hb
  rw [ha,hb,locexJet_product_rule hD n hrn hφuu hp,
    locexJet_product_rule hD n hru hφu hp,
    locexJet_product_rule hD n hrn hφvv hp,
    locexJet_product_rule hD n hrv hφv hp] at he
  have hterm : ∀ i ∈ range (n+1),
      (partialU D)^[i] (partialU D (partialU D φ)) p = (partialU D)^[i+2] φ p ∧
      (partialU D)^[i] (partialV D (partialV D φ)) p =
        partialV D (partialV D ((partialU D)^[i] φ)) p ∧
      (partialU D)^[n-i] (partialU D r) p = (partialU D)^[n+1-i] r p ∧
      (partialU D)^[i] (partialU D φ) p = (partialU D)^[i+1] φ p ∧
      (partialU D)^[n-i] (partialV D r) p = partialV D ((partialU D)^[n-i] r) p ∧
      (partialU D)^[i] (partialV D φ) p = partialV D ((partialU D)^[i] φ) p := by
    intro i hi
    have hi' := mem_range.mp hi
    refine ⟨?_,locexJet_iterU_partialVV_comm hD hcl i
      (hφ.of_le (by exact_mod_cast (by omega : i+2 ≤ n+2))) hp,?_,?_,?_,?_⟩
    · rw [show i+2 = i+(1+1) by omega, Function.iterate_add_apply]
      rfl
    · rw [show n+1-i = (n-i)+1 by omega, Function.iterate_succ_apply]
    · rw [Function.iterate_succ_apply]
    · exact locexJet_iterU_partialV_comm hD hcl (n-i)
        (hr.of_le (by exact_mod_cast (by omega : n-i+1 ≤ n+1))) hp
    · exact locexJet_iterU_partialV_comm hD hcl i
        (hφ.of_le (by exact_mod_cast (by omega : i+1 ≤ n+2))) hp
  have hsum : (∑ i ∈ range (n+1), (n.choose i : ℝ) *
        ((partialU D)^[n-i] r p *
          ((partialU D)^[i+2] φ p - partialV D (partialV D ((partialU D)^[i] φ)) p) +
        (partialU D)^[n+1-i] r p * (partialU D)^[i+1] φ p -
        partialV D ((partialU D)^[n-i] r) p * partialV D ((partialU D)^[i] φ) p)) =
      (∑ i ∈ range (n+1), (n.choose i : ℝ) * ((partialU D)^[n-i] r p *
        (partialU D)^[i] (partialU D (partialU D φ)) p)) +
      (∑ i ∈ range (n+1), (n.choose i : ℝ) * ((partialU D)^[n-i] (partialU D r) p *
        (partialU D)^[i] (partialU D φ) p)) -
      ((∑ i ∈ range (n+1), (n.choose i : ℝ) * ((partialU D)^[n-i] r p *
        (partialU D)^[i] (partialV D (partialV D φ)) p)) +
      (∑ i ∈ range (n+1), (n.choose i : ℝ) * ((partialU D)^[n-i] (partialV D r) p *
        (partialU D)^[i] (partialV D φ) p))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hterm i hi
    rw [h1,h2,h3,h4,h5,h6]
    ring
  rw [hsum,he,sub_self]


/-- Graph node LOCEX-JET: algebraic isolation of
the two leading scalar jet terms. The term r₂ φ_(l+1) is retained until J-r removes it. -/
theorem locexJet_scalar_isolate (l : ℕ) (R Rt P Pt Ptt : ℕ → ℝ)
    (hR0 : R 0 = 0) (hR1 : R 1 = 1) (hRt0 : Rt 0 = 0) (hRt1 : Rt 1 = 0)
    (h : (∑ i ∈ range (l+2), ((l+1).choose i : ℝ) *
      (R (l+1-i)*(P (i+2)-Ptt i) + R (l+2-i)*P (i+1) - Rt (l+1-i)*Pt i)) = 0) :
    (l+2 : ℝ)*P (l+2) = (l+1 : ℝ)*Ptt l - (l+1 : ℝ)*R 2*P (l+1) -
      ∑ i ∈ range l, ((l+1).choose i : ℝ) *
        (R (l+1-i)*(P (i+2)-Ptt i) + R (l+2-i)*P (i+1) - Rt (l+1-i)*Pt i) := by
  rw [sum_range_succ, sum_range_succ] at h
  have hsub1 : l+1-l = 1 := by omega
  have hsub2 : l+2-l = 2 := by omega
  have hsub3 : l+2-(l+1) = 1 := by omega
  simp only [hsub1,hsub2,hsub3,Nat.sub_self,Nat.choose_self,Nat.choose_succ_self_right,
    hR0,hR1,hRt0,hRt1,Nat.cast_one,zero_mul,one_mul,sub_zero,zero_add] at h
  push_cast at h
  linear_combination h

/-- Graph node LOCEX-JET, J-φ: the exact scalar
centre recursion, before using J-r to remove r₂. No regularity beyond r in C^(l+2)
and φ in C^(l+3) is used. The centre values here are internal pointwise inputs. -/
theorem locexJet_scalar_field {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) (l : ℕ)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (l+2 : ℕ) r D) (hφ : ContDiffOn ℝ (l+3 : ℕ) φ D)
    (heq : ∀ p ∈ D, r p * partialU D (partialU D φ) p + partialU D r p * partialU D φ p =
      r p * partialV D (partialV D φ) p + partialV D r p * partialV D φ p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hR0 : r p = 0) (hR1 : partialU D r p = 1)
    (hRt0 : partialV D r p = 0) (hRt1 : partialV D (partialU D r) p = 0) :
    (l+2 : ℝ)*(partialU D)^[l+2] φ p =
      (l+1 : ℝ)*partialV D (partialV D ((partialU D)^[l] φ)) p -
      (l+1 : ℝ)*(partialU D)^[2] r p*(partialU D)^[l+1] φ p -
      ∑ i ∈ range l, ((l+1).choose i : ℝ) *
        ((partialU D)^[l+1-i] r p *
          ((partialU D)^[i+2] φ p - partialV D (partialV D ((partialU D)^[i] φ)) p) +
        (partialU D)^[l+2-i] r p*(partialU D)^[i+1] φ p -
        partialV D ((partialU D)^[l+1-i] r) p * partialV D ((partialU D)^[i] φ) p) := by
  have he := locexJet_scalar_differentiated hD hcl (l+1) hr hφ heq p hp
  exact locexJet_scalar_isolate l
    (fun i => (partialU D)^[i] r p) (fun i => partialV D ((partialU D)^[i] r) p)
    (fun i => (partialU D)^[i] φ p) (fun i => partialV D ((partialU D)^[i] φ) p)
    (fun i => partialV D (partialV D ((partialU D)^[i] φ)) p)
    hR0 (by simpa using hR1) hRt0 (by simpa using hRt1) he

end CriticalCollapse.LocexLean
