module

public import CriticalCollapse.Proofs.ExtOwnerB.Products
public import CriticalCollapse.Proofs.P51x289.Assembly
public import CriticalCollapse.Proofs.P51x289.Rpos
public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P51E3-H13: the full BASE
and H4 predecessor conclusions imply the logarithmic-lapse mixed row.
The coefficient precedes n, kappa, the domain and fields. The commuted PDE and
exponential-jet bound are derived from the classical within-domain solution;
the top derivative is the u-slice derivative, including at V=0. -/
theorem p51e3H13_of_inputs (k : ℕ) (Λ C_B : ℝ) (K₄ : ℕ → ℝ)
    (hCB : 1 ≤ C_B) :
    ∃ K₁₃ : ℝ, 0 < K₁₃ ∧
    ∀ (n : ℕ) (κ : ℝ), ∀ uIn V₀ : ℝ, uIn < 0 → 0 < V₀ →
    |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))) →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior uIn V₀) Ω2 r φ →
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) →
    (hP51E3H4 : ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      HasDerivWithinAt (fun u => ((partialV D)^[j] φ) (u,p.2))
        (((partialV D)^[j-1] (Ode4.bn08PhiSource D r φ)) p) I p.1 ∧
      |Cm232.mixedV I D j φ p| ≤ K₄ j*|p.1|^((j:ℝ)*w-1)) →
    ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤
        K₁₃*|p.1|^((j:ℝ)*w-1) := by
  obtain ⟨A,hA,hAj⟩ := Pa236.p52gPa_lapse_jets k C_B hCB
  let S := ∑ j ∈ Finset.range (k+1), |K₄ j|
  let P := C_B+S
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hCBp : 0 < C_B := by linarith
  have hP : 0 < P := by dsimp [P]; linarith
  have hCP : C_B ≤ P := by dsimp [P]; linarith
  have hKP : ∀ j ≤ k, K₄ j ≤ P := by
    intro j hj
    have hjS : |K₄ j| ≤ S := Finset.single_le_sum
      (fun j _ => abs_nonneg (K₄ j)) (Finset.mem_range.mpr (by omega))
    dsimp [P]
    linarith [le_abs_self (K₄ j)]
  let K := (2:ℝ)^k*P*C_B+|Λ|/2*A
  refine ⟨K+1,by dsimp [K]; positivity,?_⟩
  intro n κ uIn V₀ huIn hV₀ hcut Ω2 r φ hs
  dsimp only
  intro hBase h4
  let I := Ico uIn 0
  let J := Icc 0 V₀
  let D := exterior uIn V₀
  let w := Elem.b0c n^2+1
  have hIn : I.Nontrivial := by
    refine ⟨uIn,⟨le_rfl,huIn⟩,uIn/2,⟨by linarith,by linarith⟩,?_⟩
    linarith
  have hJn : J.Nontrivial := ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩
  have hIU := Calc.uniqueDiffOn_of_ordConnected ordConnected_Ico hIn
  have hcl := Cm232.product_subset_closure_interior ordConnected_Ico ordConnected_Icc hIn hJn
  have hk := hs.1
  have hφ := hs.2.2.2.2.1
  intro p hp j hj hjk
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.ne
  have hφj : ContDiffOn ℝ j φ D := hφ.of_le (by exact_mod_cast hjk)
  have hU : ContDiffOn ℝ (j-1 : ℕ) (partialU D φ) D :=
    Calc.contDiffOn_partialU hs.2.1 (hφ.of_le (by norm_cast; omega))
  have hV : ContDiffOn ℝ (j-1 : ℕ) (partialV D φ) D :=
    Calc.contDiffOn_partialV hs.2.1 (hφ.of_le (by norm_cast; omega))
  have hub (a : ℕ) (ha : a ≤ j-1) :
      |((partialV D)^[a] (partialU D φ)) p| ≤ P*|p.1|^((a:ℝ)*w+(-1)) := by
    rw [Calc.iterate_partialV_partialU_comm hs.2.1 hcl a
      (hφ.of_le (by norm_cast; omega)) hp]
    have hmix : Cm232.mixedV I D a φ p = partialU D ((partialV D)^[a] φ) p :=
      Cm232.mixedV_eq_partialU hIU hs.2.1 (hφ.of_le (by norm_cast; omega)) hp
    rw [← hmix]
    by_cases ha0 : a=0
    · subst a
      have he : Cm232.mixedV I D 0 φ p = partialU D φ p :=
        Cm232.mixedV_eq_partialU hIU hs.2.1
          (hφ.of_le (by norm_cast; omega)) hp
      rw [he]
      simpa only [Nat.cast_zero,zero_mul,zero_add,Real.rpow_neg_one] using
        (hBase p hp).2.1.2.trans (mul_le_mul_of_nonneg_right hCP (by positivity))
    · have hh := ((h4 p hp a (by omega) (by omega)).2).trans
        (mul_le_mul_of_nonneg_right (hKP a (by omega)) (by positivity))
      simpa only [sub_eq_add_neg] using hh
  have hvb (a : ℕ) (ha : a ≤ j-1) :
      |((partialV D)^[a] (partialV D φ)) p| ≤ C_B*|p.1|^((a:ℝ)*w+w) := by
    simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
      (hBase p hp).2.2.1 (a+1) (by omega) (by omega)
  have hprod := ExtOwnerB.normal_product_bound ordConnected_Icc hJn hs.2.1 hU hV hp hx hub hvb
  have hΩ : ContDiffOn ℝ (j-1 : ℕ) Ω2 D := hs.2.2.1.of_le (by norm_cast; omega)
  have hAj' := hAj D Ω2 hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1 p.1 V₀ |p.1| w hV₀ hx
    (fun t ht => ⟨hp.1,ht⟩)
    (fun t ht => ((hBase (p.1,t) ⟨hp.1,ht⟩).2.2.2.2.2.2.2.1.2).trans
      (by gcongr; nlinarith [Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]))
    (fun a ha hak t ht => ((hBase (p.1,t) ⟨hp.1,ht⟩).2.2.2.2.2.2.2.2 a ha (by omega)).trans
      (by gcongr; linarith))
    (j-1) (by omega) p.2 hp.2
  have hc : ((j-1:ℕ):ℝ)=(j:ℝ)-1 := by rw [Nat.cast_sub hj,Nat.cast_one]
  have hpw : |p.1|^(w-1)*(|p.1|^w)^(j-1) = |p.1|^((j:ℝ)*w-1) := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,hc]
    congr 1
    ring
  rw [mul_assoc,hpw] at hAj'
  rw [hc,show ((j:ℝ)-1)*w+(-1)+w=(j:ℝ)*w-1 by ring] at hprod
  have hpow : (2:ℝ)^(j-1) ≤ 2^k :=
    pow_le_pow_right₀ (by norm_num) ((Nat.sub_le j 1).trans hjk)
  have hprod' : |((partialV D)^[j-1] (fun q => partialU D φ q*partialV D φ q)) p| ≤
      (2:ℝ)^k*P*C_B*|p.1|^((j:ℝ)*w-1) := hprod.trans (by gcongr)
  have hlog := Bnc04b.auxiliaryNormal_log_hierarchy ordConnected_Icc hJn hs
    (show j-1+1 ≤ k by omega) hp
  have hcollar := p51e3Rpos_of_inputs n k κ C_B uIn V₀ hCB hcut Ω2 r φ hBase
  have hrpos : ∀ q ∈ D, 0 < r q := by
    intro q hq
    exact (div_pos (abs_pos.mpr hq.1.2.ne) (by norm_num)).trans_le (hcollar q hq).1
  have hm := (p51e3Mix ordConnected_Ico ordConnected_Icc hIn hJn hs hrpos).1 j hj hjk p hp
  have he : Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p =
      ((partialV D)^[j-1] (Ode4.bn08LogSource Λ D Ω2 φ)) p := hm.2.derivWithin (hIU p.1 hp.1)
  rw [he]
  change ((partialV D)^[j-1] (Ode4.bn08LogSource Λ D Ω2 φ)) p = _ at hlog
  rw [hlog]
  have ht := abs_add_le
    (-Bnc04b.auxiliaryJetProduct (j-1)
      (fun a => ((partialV D)^[a] (partialU D φ)) p)
      (fun a => ((partialV D)^[a] (partialV D φ)) p))
    ((Λ/2)*((partialV D)^[j-1] Ω2) p)
  rw [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  have heprod : ((partialV D)^[j-1] (fun q => partialU D φ q*partialV D φ q)) p =
      Bnc04b.auxiliaryJetProduct (j-1)
        (fun a => ((partialV D)^[a] (partialU D φ)) p)
        (fun a => ((partialV D)^[a] (partialV D φ)) p) :=
    Bnc04b.auxiliaryNormal_product ordConnected_Icc hJn hs.2.1 hU hV hp
  rw [heprod] at hprod' 
  have hpot := mul_le_mul_of_nonneg_left hAj' (by positivity : 0 ≤ |Λ|/2)
  change |-Bnc04b.auxiliaryJetProduct (j-1)
      (fun a => ((partialV D)^[a] (partialU D φ)) p)
      (fun a => ((partialV D)^[a] (partialV D φ)) p) +
      (Λ/2)*((partialV D)^[j-1] Ω2) p| ≤ (K+1)*|p.1|^((j:ℝ)*w-1)
  apply ht.trans
  change |Bnc04b.auxiliaryJetProduct (j-1)
      (fun a => ((partialV D)^[a] (partialU D φ)) p)
      (fun a => ((partialV D)^[a] (partialV D φ)) p)| +
      |Λ|/2*|((partialV D)^[j-1] Ω2) p| ≤ (K+1)*|p.1|^((j:ℝ)*w-1)
  dsimp only [K]
  nlinarith [Real.rpow_pos_of_pos hx ((j:ℝ)*w-1)]

end CriticalCollapse.ExtOwnerD
