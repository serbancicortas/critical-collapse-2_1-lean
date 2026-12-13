module

public import CriticalCollapse.Proofs.ExtOwnerC.WeightedJets
public import CriticalCollapse.Proofs.ExtOwnerC.Mix
public import CriticalCollapse.Proofs.P51x289.Rpos

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P51E3-H9: the radius
mixed row through i=k+1 follows on the limit itself from the full BASE
conclusion. K9 is chosen before the domain and all three fields. The
highest derivative is the classical u-slice derivative. -/
theorem p51e3H9_of_inputs (n k : ℕ) (Λ κ C_B : ℝ) (hC_B : 1 ≤ C_B) :
    ∃ K₉ : ℝ, 0 < K₉ ∧ ∀ uIn V₀ : ℝ, uIn < 0 → 0 < V₀ →
    |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))) →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (P51x289.exterior uIn V₀) Ω2 r φ →
    let D := P51x289.exterior uIn V₀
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
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w)))  →
    ∀ p ∈ D, ∀ i ≤ k+1,
      (1 ≤ i → HasDerivWithinAt (fun u => ((partialV D)^[i] r) (u,p.2))
        (((partialV D)^[i-1] (Ode4.bn08RadiusSource Λ Ω2 r)) p) (Ico uIn 0) p.1) ∧
      |Cm232.mixedV (Ico uIn 0) D i r p| ≤ K₉*|p.1|^((i:ℝ)*w) := by
  obtain ⟨A,hA,hLap⟩ := p51e3Fdb_lapse k C_B hC_B
  let K₉ := 1+(|Λ|/2)*(2^k*A*C_B)
  have hCBp : 0 < C_B := by linarith
  have hK : 0 < K₉ := by dsimp [K₉]; positivity
  refine ⟨K₉,hK,?_⟩
  intro uIn V₀ huIn hV₀ hcut Ω2 r φ hs
  dsimp only
  intro hBase
  let D := P51x289.exterior uIn V₀
  let I := Ico uIn 0
  let J := Icc 0 V₀
  let w := Elem.b0c n^2+1
  have hIn : I.Nontrivial := by
    refine ⟨uIn,⟨le_rfl,huIn⟩,uIn/2,⟨by linarith,by linarith⟩,?_⟩
    linarith
  have hJn : J.Nontrivial := ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩
  have hIU := Calc.uniqueDiffOn_of_ordConnected ordConnected_Ico hIn
  have hJU := Calc.uniqueDiffOn_of_ordConnected ordConnected_Icc hJn
  have hcollar := P51x289.p51e3Rpos_of_inputs n k κ C_B uIn V₀ hC_B hcut Ω2 r φ hBase
  have hrpos : ∀ p ∈ D, 0 < r p := by
    intro p hp
    exact lt_of_lt_of_le (by exact div_pos (abs_pos.mpr hp.1.2.ne) (by norm_num) : 0 < |p.1|/4) (hcollar p hp).1
  have hlap : ∀ a ≤ k, ∀ p ∈ D,
      |((partialV D)^[a] Ω2) p| ≤ A*|p.1|^(w-1+(a:ℝ)*w) := by
    intro a ha p hp
    exact hLap I J ordConnected_Ico ordConnected_Icc hIn hJn Λ w Ω2 r φ hs
      (fun q hq => (hBase q hq).2.2.2.2.2.2.2.1.2)
      (fun j hj hjk q hq => (hBase q hq).2.2.2.2.2.2.2.2 j hj hjk)
      a ha p hp hp.1.2.ne
  intro p hp i hi
  refine ⟨fun hi1 => (P51x289.p51e3Mix ordConnected_Ico ordConnected_Icc hIn hJn hs hrpos).2.1 i hi1 hi p hp,?_⟩
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.ne
  have hpow (a : ℕ) : (|p.1|^w)^a = |p.1|^((a:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]; congr 1; ring
  by_cases hi0 : i = 0
  · subst i
    have he : Cm232.mixedV I D 0 r p = partialU D r p :=
      Cm232.mixedV_eq_partialU hIU hs.2.1
        (hs.2.2.2.1.of_le (by norm_cast; omega)) hp
    rw [he]
    simpa only [Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one] using
      (hcollar p hp).2.1.trans (show (3/4:ℝ) ≤ K₉ by
        dsimp only [K₉]
        have ht : 0 ≤ (|Λ|/2)*(2^k*A*C_B) := by positivity
        linarith)
  have him : i-1 ≤ k := by omega
  have hm := (P51x289.p51e3Mix ordConnected_Ico ordConnected_Icc hIn hJn hs hrpos).2.1
    i (by omega) hi p hp
  have he : Cm232.mixedV I D i r p =
      ((partialV D)^[i-1] (Ode4.bn08RadiusSource Λ Ω2 r)) p :=
    hm.derivWithin (hIU p.1 hp.1)
  rw [he]
  let f := fun V => Ω2 (p.1,V)
  let g := fun V => r (p.1,V)
  have htrace : ∀ V ∈ J, (p.1,V) ∈ D := fun V hV => ⟨hp.1,hV⟩
  have hf : ContDiffOn ℝ (i-1 : ℕ) f J :=
    (hs.2.2.1.of_le (by exact_mod_cast him)).comp
      (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hg : ContDiffOn ℝ (i-1 : ℕ) g J :=
    (hs.2.2.2.1.of_le (by exact_mod_cast (him.trans (Nat.le_succ k)))).comp
      (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hfb : ∀ a ≤ i-1, |iteratedDerivWithin a f J p.2| ≤
      A*|p.1|^(w-1)*(|p.1|^w)^a := by
    intro a ha
    rw [← Bt233.iterate_partialV_trace hJU hs.2.1 htrace a
      (hs.2.2.1.of_le (by exact_mod_cast (ha.trans him))) p.2 hp.2,
      hpow, mul_assoc, ← Real.rpow_add hx]
    exact hlap a (ha.trans him) p hp
  have hgb : ∀ a ≤ i-1, |iteratedDerivWithin a g J p.2| ≤
      C_B*|p.1| *(|p.1|^w)^a := by
    intro a ha
    rw [← Bt233.iterate_partialV_trace hJU hs.2.1 htrace a
      (hs.2.2.2.1.of_le (by exact_mod_cast ((ha.trans him).trans (Nat.le_succ k)))) p.2 hp.2, hpow]
    calc
      _ ≤ C_B*|p.1|^((a:ℝ)*w+1) := (hBase p hp).2.2.2.2.2.2.1 a (by omega)
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]; ring
  have hb := Pa236.p52gPa_product_bound hJU hp.2 hf hg (by positivity : 0 ≤ |p.1|^w) hfb hgb
  have hsum : (∑ a ∈ Finset.range (i-1+1), ((i-1).choose a:ℝ)) = 2^(i-1) := by
    exact_mod_cast Nat.sum_range_choose (i-1)
  rw [hsum] at hb
  have hscale : |p.1|^(w-1)*|p.1| *(|p.1|^w)^(i-1) = |p.1|^((i:ℝ)*w) := by
    have hexp : |p.1|^(w-1)*|p.1| = |p.1|^w := by
      calc
        _ = |p.1|^(w-1)*|p.1|^(1:ℝ) := by rw [Real.rpow_one]
        _ = |p.1|^((w-1)+1) := (Real.rpow_add hx _ _).symm
        _ = _ := by congr 1; ring
    rw [hpow, hexp, ← Real.rpow_add hx]
    congr 1
    have hc : ((i-1:ℕ):ℝ) = (i:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    rw [hc]; ring
  have hpowle : (2:ℝ)^(i-1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) him
  have hprod : |iteratedDerivWithin (i-1) (f*g) J p.2| ≤
      2^k*A*C_B*|p.1|^((i:ℝ)*w) := by
    calc
      _ ≤ 2^(i-1)*A*C_B*|p.1|^(w-1)*|p.1| *(|p.1|^w)^(i-1) := hb
      _ = (2^(i-1)*A*C_B)*|p.1|^((i:ℝ)*w) := by rw [← hscale]; ring
      _ ≤ _ := by gcongr
  have hsrc := (Bnc04b.auxiliarySources hs hrpos).2.2.1
  rw [Bt233.iterate_partialV_trace hJU hs.2.1 htrace (i-1)
    (hsrc.of_le (by exact_mod_cast him)) p.2 hp.2]
  have hident : (fun V => Ode4.bn08RadiusSource Λ Ω2 r (p.1,V)) =
      (fun V => (Λ/2)*(f*g) V) := by funext V; dsimp [Ode4.bn08RadiusSource,f,g]; ring
  rw [hident,iteratedDerivWithin_const_mul_field,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (|Λ|/2)*(2^k*A*C_B*|p.1|^((i:ℝ)*w)) := by gcongr
    _ ≤ K₉*|p.1|^((i:ℝ)*w) := by dsimp [K₉]; nlinarith [Real.rpow_pos_of_pos hx ((i:ℝ)*w)]

end CriticalCollapse.ExtOwnerC
