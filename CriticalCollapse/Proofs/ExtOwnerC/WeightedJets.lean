module

public import CriticalCollapse.Proofs.P51x289.Mix
public import CriticalCollapse.Proofs.Pa236.Exponential
public import CriticalCollapse.Proofs.Fb241.Rescale

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P51E3-FDB, analytic intermediate: the lapse V-jets have weight c²+jw. The coefficient is
chosen before the domain, solution, and all weight scales. -/
theorem p51e3Fdb_lapse (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (I J : Set ℝ), I.OrdConnected → J.OrdConnected →
      I.Nontrivial → J.Nontrivial → ∀ (Λ w : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ →
      (∀ p ∈ I ×ˢ J, Ω2 p ≤ C*|p.1|^(w-1)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ p ∈ I ×ˢ J,
        |((partialV (I ×ˢ J))^[j] (fun q => Real.log (Ω2 q))) p| ≤
          C*|p.1|^((j:ℝ)*w)) →
      ∀ j ≤ k, ∀ p ∈ I ×ˢ J, p.1 ≠ 0 →
        |((partialV (I ×ˢ J))^[j] Ω2) p| ≤ A*|p.1|^(w-1+(j:ℝ)*w) := by
  obtain ⟨A,hA,hbound⟩ := Pa236.p52gPa_exponential_jets k C C
    (by linarith) (by linarith)
  refine ⟨A,hA,?_⟩
  intro I J hI hJ hIn hJn Λ w Ω2 r φ hs hΩ hl j hj p hp hu
  let D := I ×ˢ J
  let f := fun V => Real.log (Ω2 (p.1,V))
  have hJU := Calc.uniqueDiffOn_of_ordConnected hJ hJn
  have htrace : ∀ V ∈ J, (p.1,V) ∈ D := fun V hV => ⟨hp.1,hV⟩
  have hΩpos : ∀ q ∈ D, 0 < Ω2 q := hs.2.2.2.2.2.1
  have hlog : ContDiffOn ℝ k (fun q => Real.log (Ω2 q)) D :=
    hs.2.2.1.log (fun q hq => (hΩpos q hq).ne')
  have hf : ContDiffOn ℝ k f J :=
    hlog.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hx : 0 < |p.1| := abs_pos.mpr hu
  have hpow (i : ℕ) : (|p.1|^w)^i = |p.1|^((i:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]; congr 1; ring
  have hb := hbound J hJU f hf (|p.1|^(w-1)) (|p.1|^w)
    (by positivity) (by positivity)
    (by intro V hV; dsimp [f]; rw [Real.exp_log (hΩpos _ (htrace V hV))]; exact hΩ _ (htrace V hV))
    (by
      intro i hi hik V hV
      rw [← Bt233.iterate_partialV_trace hJU hs.2.1 htrace i
        (hlog.of_le (by exact_mod_cast hik)) V hV, hpow]
      exact hl i hi hik _ (htrace V hV)) j hj p.2 hp.2
  have he : EqOn (fun V => Real.exp (f V)) (fun V => Ω2 (p.1,V)) J := by
    intro V hV
    exact Real.exp_log (hΩpos _ (htrace V hV))
  rw [iteratedDerivWithin_congr he hp.2,
    ← Bt233.iterate_partialV_trace hJU hs.2.1 htrace j
      (hs.2.2.1.of_le (by exact_mod_cast hj)) p.2 hp.2, hpow,
    mul_assoc, ← Real.rpow_add hx] at hb
  exact hb

/-- Graph node P51E3-FDB, analytic intermediate: reciprocal V-jets have weight jw-1 from H8 and the source
radius collar. The coefficient depends only on k and C. -/
theorem p51e3Fdb_reciprocal (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (I J : Set ℝ), I.OrdConnected → J.OrdConnected →
      I.Nontrivial → J.Nontrivial → ∀ (Λ w : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ →
      (∀ p ∈ I ×ˢ J, 0 < r p) →
      (∀ p ∈ I ×ˢ J, |p.1|/4 ≤ r p) →
      (∀ j ≤ k, ∀ p ∈ I ×ˢ J,
        |((partialV (I ×ˢ J))^[j] r) p| ≤ C*|p.1|^((j:ℝ)*w+1)) →
      ∀ j ≤ k, ∀ p ∈ I ×ˢ J, p.1 ≠ 0 →
        |((partialV (I ×ˢ J))^[j] (fun q => (r q)⁻¹)) p| ≤
          A*|p.1|^((j:ℝ)*w-1) := by
  obtain ⟨A,hA,hbound⟩ := Fb241.p52gLr_reciprocal_weighted k C hC
  refine ⟨A,hA,?_⟩
  intro I J hI hJ hIn hJn Λ w Ω2 r φ hs hr hrlo hR j hj p hp hu
  let D := I ×ˢ J
  let f := fun V => r (p.1,V)
  have hJU := Calc.uniqueDiffOn_of_ordConnected hJ hJn
  have htrace : ∀ V ∈ J, (p.1,V) ∈ D := fun V hV => ⟨hp.1,hV⟩
  have hrk : ContDiffOn ℝ k r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have hf : ContDiffOn ℝ k f J :=
    hrk.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hfn : ∀ V ∈ J, f V ≠ 0 := fun V hV => (hr _ (htrace V hV)).ne'
  have hx : 0 < |p.1| := abs_pos.mpr hu
  have hpow (i : ℕ) : (|p.1|^w)^i = |p.1|^((i:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]; congr 1; ring
  have hfb : ∀ i ≤ k, |iteratedDerivWithin i f J p.2| ≤ C*|p.1| *(|p.1|^w)^i := by
    intro i hi
    rw [← Bt233.iterate_partialV_trace hJU hs.2.1 htrace i
      (hrk.of_le (by exact_mod_cast hi)) p.2 hp.2, hpow]
    calc
      _ ≤ C*|p.1|^((i:ℝ)*w+1) := hR i hi p hp
      _ = C*|p.1| * |p.1|^((i:ℝ)*w) := by rw [Real.rpow_add hx, Real.rpow_one]; ring
  have hb := (hbound J J hJU hJU f f hf hf hfn hfn
    p.2 p.2 |p.1| (|p.1|^w) 0 hp.2 hp.2 hx (by positivity) (by norm_num)
    (hrlo p hp) (hrlo p hp) hfb hfb (by intro i hi; simp) j hj).1
  dsimp only [f] at hb
  rw [← Bt233.iterate_partialV_trace (f := fun q => (r q)⁻¹) hJU hs.2.1 htrace j
    ((hrk.inv (fun q hq => (hr q hq).ne')).of_le (by exact_mod_cast hj)) p.2 hp.2,
    hpow] at hb
  calc
    _ ≤ (A/|p.1|)*|p.1|^((j:ℝ)*w) := hb
    _ = A*|p.1|^((j:ℝ)*w-1) := by
      rw [show (j:ℝ)*w-1 = (j:ℝ)*w+(-1:ℝ) by ring,
        Real.rpow_add hx, Real.rpow_neg_one]
      ring

end CriticalCollapse.ExtOwnerC
