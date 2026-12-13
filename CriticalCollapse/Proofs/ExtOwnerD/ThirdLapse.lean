module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralTransport
public import CriticalCollapse.Proofs.ExtOwnerD.RestrictedEquations
public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryExponential
public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryAlgebra

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-TOP, quantitative log-lapse step: twice commuting the lapse equation and integrating from L4
bounds the third log-lapse jet. Only second-order log-lapse bounds and
lower mixed scalar jets are used together with the third scalar estimate. -/
theorem third_lapse_of_lower_jets (Λ β C M P H : ℝ)
    (hβ : 1 ≤ β) (hC : 1 ≤ C) (hM : 0 ≤ M) (hP : 0 ≤ P) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (a b T : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ), a < b → b < 0 → 0 < T →
    let D := Icc a b ×ˢ Icc 0 T
    let ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 3 Λ D Ω2 r φ →
    (∀ p ∈ D, 0 < r p) →
    (∀ p ∈ D, Ω2 p ≤ C*|p.1|^(β-1)) →
    (∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |((partialV D)^[j] ω) p| ≤ C*|p.1|^((j:ℝ)*β)) →
    (∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |((partialV D)^[j] φ) p| ≤ P*|p.1|^((j:ℝ)*β)) →
    (∀ p ∈ D, ∀ j ≤ 2,
      |Cm232.mixedV (Icc a b) D j φ p| ≤ M*|p.1|^((j:ℝ)*β-1)) →
    (∀ V ∈ Icc 0 T, |((partialV D)^[3] ω) (b,V)| ≤ H*|b|^(3*β)) →
    ∀ p ∈ D, |((partialV D)^[3] ω) p| ≤ K*|p.1|^(3*β) := by
  have hCp : 0 < C := by linarith
  obtain ⟨A,hA,hExp⟩ := boundary_exponential_jets 2 C C hCp hCp.le
  let S := 4*M*P+|Λ|/2*A
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let K := H+S+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro a b T Ω2 r φ hab hb hT
  dsimp only
  intro hs hrpos hΩ hl hφ hm hedge
  let D := Icc a b ×ˢ Icc 0 T
  let ω := fun p => Real.log (Ω2 p)
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hIU := uniqueDiffOn_Icc hab
  have hJU := uniqueDiffOn_Icc hT
  have hω : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hres : ∀ p ∈ D, |Cm232.mixedV (Icc a b) D 3 ω p| ≤ S*|p.1|^(3*β-1) := by
    intro p hp
    let x := |p.1|
    let t := x^β
    have hx : 0 < x := abs_pos.mpr (hp.1.2.trans_lt hb).ne
    have ht : 0 < t := Real.rpow_pos_of_pos hx _
    have hpow (j : ℕ) : t^j = x^((j:ℝ)*β) := by
      dsimp [t]; rw [← Real.rpow_mul_natCast hx.le]; congr 1; ring
    have hscale (j : ℕ) : t^j/x = x^((j:ℝ)*β-1) := by
      rw [hpow,Real.rpow_sub hx,Real.rpow_one]
    let jet := fun f j => ((partialV D)^[j] f) p
    let mix := fun j => Cm232.mixedV (Icc a b) D j φ p
    have htrace : ∀ V ∈ Icc 0 T, (p.1,V) ∈ D := fun V hV => ⟨hp.1,hV⟩
    have hslice : ContDiffOn ℝ 2 (fun V => ω (p.1,V)) (Icc 0 T) :=
      (hω.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) htrace
    have he := hExp (Icc 0 T) hJU (fun V => ω (p.1,V)) hslice p.2
      (x^(β-1)) t hp.2 (by positivity) ht.le
      (by rw [Real.exp_log (hs.2.2.2.2.2.1 p hp)]; exact hΩ p hp)
      (by
        intro j hj hj2
        rw [← Bt233.iterate_partialV_trace hJU hs.2.1 htrace j
          (hω.of_le (by norm_cast; omega)) p.2 hp.2,hpow]
        exact hl p hp j hj hj2) 2 (by omega)
    have hexp : EqOn (fun V => Real.exp (ω (p.1,V))) (fun V => Ω2 (p.1,V)) (Icc 0 T) :=
      fun V hV => Real.exp_log (hs.2.2.2.2.2.1 (p.1,V) (htrace V hV))
    rw [iteratedDerivWithin_congr hexp hp.2,
      ← Bt233.iterate_partialV_trace hJU hs.2.1 htrace 2
        (hs.2.2.1.of_le (by norm_num)) p.2 hp.2] at he
    have hwt : x^(β-1)*t^2 = t^3/x := by
      rw [hscale,hpow,← Real.rpow_add hx]; congr 1; norm_num; ring
    have hΩ2 : |jet Ω2 2| ≤ A*(t^3/x) := he.trans_eq (by rw [mul_assoc,hwt])
    have hconv := boundary_convolution_bound (n := 2) (by positivity : 0 ≤ M/x)
      (by positivity : 0 ≤ P*t) ht.le mix (fun j => jet φ (j+1))
      (by
        intro j hj
        rw [show M/x*t^j = M*(t^j/x) by ring,hscale]
        exact hm p hp j hj)
      (by
        intro j hj
        rw [show P*t*t^j = P*t^(j+1) by rw [pow_succ]; ring,hpow]
        exact hφ p hp (j+1) (by omega) (by omega))
    have hconv' : |Bnc04b.auxiliaryJetProduct 2 mix (fun j => jet φ (j+1))| ≤
        4*M*P*(t^3/x) := hconv.trans_eq (by norm_num; ring)
    have hid := (restricted_mixed_hierarchy ordConnected_Icc ordConnected_Icc
      hIn hJn hs hrpos hp).2.2 2 (by omega)
    change Cm232.mixedV (Icc a b) D 3 ω p =
      -Bnc04b.auxiliaryJetProduct 2 mix (fun j => jet φ (j+1))+(Λ/2)*jet Ω2 2 at hid
    rw [hid]
    have hh := abs_add_le (-Bnc04b.auxiliaryJetProduct 2 mix (fun j => jet φ (j+1)))
      ((Λ/2)*jet Ω2 2)
    rw [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    have hpot := mul_le_mul_of_nonneg_left hΩ2 (by positivity : 0 ≤ |Λ|/2)
    have hsum : |Bnc04b.auxiliaryJetProduct 2 mix (fun j => jet φ (j+1))|+
        |Λ|/2*|jet Ω2 2| ≤ S*(t^3/x) := by
      dsimp only [S]
      nlinarith [hconv',hpot]
    apply (hh.trans hsum).trans_eq
    rw [hscale]
    norm_num [x]
  intro p hp
  let g := fun s => ((partialV D)^[3] ω) (s,p.2)
  let dg := fun s => ((partialV D)^[2] (Ode4.bn08LogSource Λ D Ω2 φ)) (s,p.2)
  have hsub : Icc p.1 b ⊆ Icc a b := Icc_subset_Icc hp.1.1 le_rfl
  have hd : ∀ s ∈ Icc p.1 b, HasDerivWithinAt g (dg s) (Icc p.1 b) s := by
    intro s hs'
    exact ((P51x289.p51e3Mix ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos).1
      3 (by omega) (by omega) (s,p.2) ⟨hsub hs',hp.2⟩).2.mono hsub
  have hbnd : ∀ s ∈ Icc p.1 b, |dg s| ≤ S*|s|^(3*β-1) := by
    intro s hs'
    have hh := ((P51x289.p51e3Mix ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos).1
      3 (by omega) (by omega) (s,p.2) ⟨hsub hs',hp.2⟩).2
    have hmixed := hh.derivWithin (hIU s (hsub hs'))
    change Cm232.mixedV (Icc a b) D 3 ω (s,p.2) = dg s at hmixed
    rw [← hmixed]
    exact hres (s,p.2) ⟨hsub hs',hp.2⟩
  have hh := outgoing_weighted_bound hp.1.2 hb hS hH
    (show 1 ≤ 3*β by linarith) hd hbnd (hedge p.2 hp.2)
  exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity))

end CriticalCollapse.ExtOwnerD
