module

public import CriticalCollapse.Proofs.Locex173.WcAux
public import CriticalCollapse.Proofs.Locex173.RadiusWb

/-!
The commuted scalar equation in part 1 of LOCEX-W, clause (W-c)
(proof step 1 L.295-L.302).
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Finset Loc4 CriticalCollapse.LocexLean CriticalCollapse.Locex161

/-- The regularized radius `R(ρ,t) := ∫₀¹ r_ρ(sρ,t) ds` of (W-b), on the
sideways trapezoid `T(u,v)`, with the within-`T` radial partial. -/
noncomputable def locexR (u v : ℝ) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2)

/-- Splitting off the `a = 0` term of a binomial Leibniz sum. -/
theorem sum_antidiagonal_choose_split (k : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) * f ij.1 ij.2 =
      f 0 k + ∑ i ∈ Icc 1 k, (k.choose i : ℝ) * f i (k - i) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k.choose i : ℝ) * f i j) k,
    Finset.sum_range_succ']
  have hI : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.add_sub_cancel]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm 1 i]

/-- Graph node LOCEX-W, clause (W-c), commuted equation (proof
L.295-L.302): let `u < v`, `T = T(u,v)`, `k ∈ ℕ` (the source states `k ≥ 1`; `k = 0` is the uncommuted case, `G_0 = 0`), `r, φ ∈ C^{k+2}(T)`, `r > 0` and `r_ρ > 0` on
`T ∖ Γ`, (ρt1) `φ_ρρ − φ_tt + (r_ρ/r)φ_ρ = (r_t/r)φ_t` on `T ∖ Γ`, and the centre data
`r = 0, r_ρ = 1, φ = F, φ_ρ = 0` on `Γ ∩ T`. Put `ψ_j := ∂_t^j φ` and `R := ∫₀¹ r_ρ(sρ,t) ds`.
Then on `T ∖ Γ`
`ψ_{k,ρρ} − ψ_{k,tt} + (r_ρ/r)ψ_{k,ρ} = (r_t/r)ψ_{k,t} + G_k`,
`G_k = Σ_{a=1}^{k} C(k,a)[∂_t^a(R_t/R)·ψ_{k−a,t} − ∂_t^a(R_ρ/R)·ψ_{k−a,ρ}]`, `G_k ∈ C⁰(T)`, and
the data are `ψ_k = F^{(k)}` (within `[u,v]`) and `ψ_{k,ρ} = 0` on `Γ`. -/
theorem locexW_commutedEquation {u v : ℝ} (huv : u < v) (k : ℕ)
    {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hr : ContDiffOn ℝ (k + 2 : ℕ) r (energyTrapezoid u v))
    (hφ : ContDiffOn ℝ (k + 2 : ℕ) φ (energyTrapezoid u v))
    (hrpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < r p)
    (_hrρpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < partialU (energyTrapezoid u v) r p)
    (hwave : ∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) φ) p
          - partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) φ) p
          + (partialU (energyTrapezoid u v) r p / r p) * partialU (energyTrapezoid u v) φ p
        = (partialV (energyTrapezoid u v) r p / r p) * partialV (energyTrapezoid u v) φ p)
    (hr0 : ∀ t ∈ Icc u v, r (0, t) = 0)
    (hr1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) r (0, t) = 1)
    (hφ0 : ∀ t ∈ Icc u v, φ (0, t) = F t)
    (hφ1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) φ (0, t) = 0) :
    (∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v)
          ((partialV (energyTrapezoid u v))^[k] φ)) p
        - partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v)
          ((partialV (energyTrapezoid u v))^[k] φ)) p
        + (partialU (energyTrapezoid u v) r p / r p)
          * partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] φ) p
      = (partialV (energyTrapezoid u v) r p / r p)
          * partialV (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] φ) p
        + ∑ a ∈ Icc 1 k, (k.choose a : ℝ) *
          ((partialV (energyTrapezoid u v))^[a]
              (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p
            * partialV (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k - a] φ) p
           - (partialV (energyTrapezoid u v))^[a]
              (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p
            * partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k - a] φ) p)) ∧
    ContinuousOn (fun p => ∑ a ∈ Icc 1 k, (k.choose a : ℝ) *
          ((partialV (energyTrapezoid u v))^[a]
              (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p
            * partialV (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k - a] φ) p
           - (partialV (energyTrapezoid u v))^[a]
              (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p
            * partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k - a] φ) p))
      (energyTrapezoid u v) ∧
    (∀ t ∈ Icc u v,
      (partialV (energyTrapezoid u v))^[k] φ (0, t) = iteratedDerivWithin k F (Icc u v) t) ∧
    (∀ t ∈ Icc u v,
      partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] φ) (0, t) = 0) := by
  obtain ⟨-, -, hRreg0, -, -, hfactor0, hRpos0, hcoef0⟩ :=
    locexW_radiusFactorization huv k hr hr0 hr1 hrpos
  set T := energyTrapezoid u v with hTdef
  set R := locexR u v r with hRdef
  have hs : UniqueDiffOn ℝ T := trapezoid_uniqueDiffOn huv
  have hRreg : ContDiffOn ℝ (k + 1 : ℕ) R T := hRreg0
  have hRpos : ∀ p ∈ T, 0 < R p := hRpos0
  have hcoef : ∀ p ∈ T, 0 < p.1 →
      partialU T r p / r p = 1 / p.1 + partialU T R p / R p ∧
        partialV T r p / r p = partialV T R p / R p := hcoef0
  -- regularity bookkeeping
  have hU : ∀ {n : ℕ} {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) g T →
      ContDiffOn ℝ n (partialU T g) T := by
    intro n g hg; rw [Loc4b.partialU_eq_dirD]; exact contDiffOn_dirD hs hg
  have hV : ∀ {n : ℕ} {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) g T →
      ContDiffOn ℝ n (partialV T g) T := by
    intro n g hg; rw [Loc4b.partialV_eq_dirD]; exact contDiffOn_dirD hs hg
  set a : ℝ × ℝ → ℝ := fun q => partialU T R q / R q with hadef
  set b : ℝ × ℝ → ℝ := fun q => partialV T R q / R q with hbdef
  have hRk : ContDiffOn ℝ k R T := hRreg.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have ha : ContDiffOn ℝ k a T := (hU hRreg).div hRk fun q hq => (hRpos q hq).ne'
  have hb : ContDiffOn ℝ k b T := (hV hRreg).div hRk fun q hq => (hRpos q hq).ne'
  have hφU : ContDiffOn ℝ (k + 1 : ℕ) (partialU T φ) T := hU hφ
  have hφV : ContDiffOn ℝ (k + 1 : ℕ) (partialV T φ) T := hV hφ
  have hφUk : ContDiffOn ℝ k (partialU T φ) T :=
    hφU.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have hφVk : ContDiffOn ℝ k (partialV T φ) T :=
    hφV.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have hφUU : ContDiffOn ℝ k (partialU T (partialU T φ)) T := hU hφU
  have hφVV : ContDiffOn ℝ k (partialV T (partialV T φ)) T := hV hφV
  -- the multiplied equation `ρ B + φ_ρ = 0` on all of `T`
  set B : ℝ × ℝ → ℝ := fun q =>
    ((partialU T (partialU T φ) q - partialV T (partialV T φ) q) + a q * partialU T φ q)
      - b q * partialV T φ q with hBdef
  have hB : ContDiffOn ℝ k B T := ((hφUU.sub hφVV).add (ha.mul hφUk)).sub (hb.mul hφVk)
  set Q : ℝ × ℝ → ℝ := fun q => q.1 * B q + partialU T φ q with hQdef
  have hQc : ContinuousOn Q T :=
    (continuousOn_fst.mul hB.continuousOn).add hφU.continuousOn
  have hQoff : EqOn Q (fun _ => 0) {q | q ∈ T ∧ 0 < q.1} := by
    rintro p ⟨hp, hρ⟩
    have hw := hwave p hp hρ
    rw [(hcoef p hp hρ).1, (hcoef p hp hρ).2] at hw
    have h1 : p.1 * (1 / p.1) = 1 := by field_simp
    simp only [hQdef, hBdef, hadef, hbdef]
    linear_combination p.1 * hw - partialU T φ p * h1
  have hQ0 : EqOn Q (fun _ => 0) T :=
    hQoff.of_subset_closure hQc continuousOn_const (fun q hq => hq.1)
      (trapezoid_subset_closure_offCentre huv)
  have hQk := iterate_partialV_eqOn_zero hQ0 k
  have hcomm := (Function.Commute.refl (partialV T))
  refine ⟨fun p hp hρ => ?_, ?_, ?_, ?_⟩
  · -- expand `∂_t^k Q = 0`
    have e1 : (partialV T)^[k] Q p =
        (partialV T)^[k] (fun q => q.1 * B q) p + (partialV T)^[k] (partialU T φ) p :=
      iterate_partialV_add hs k (contDiffOn_fst.mul hB) hφUk hp
    have e2 : (partialV T)^[k] (fun q => q.1 * B q) p = p.1 * (partialV T)^[k] B p :=
      iterate_partialV_fst_mul hs k hB hp
    have eB1 : (partialV T)^[k] B p =
        (partialV T)^[k] (fun q => (partialU T (partialU T φ) q - partialV T (partialV T φ) q)
          + a q * partialU T φ q) p - (partialV T)^[k] (fun q => b q * partialV T φ q) p :=
      iterate_partialV_sub hs k ((hφUU.sub hφVV).add (ha.mul hφUk)) (hb.mul hφVk) hp
    have eB2 : (partialV T)^[k] (fun q => (partialU T (partialU T φ) q
          - partialV T (partialV T φ) q) + a q * partialU T φ q) p =
        (partialV T)^[k] (fun q => partialU T (partialU T φ) q - partialV T (partialV T φ) q) p
          + (partialV T)^[k] (fun q => a q * partialU T φ q) p :=
      iterate_partialV_add hs k (hφUU.sub hφVV) (ha.mul hφUk) hp
    have eB3 : (partialV T)^[k] (fun q => partialU T (partialU T φ) q
          - partialV T (partialV T φ) q) p =
        (partialV T)^[k] (partialU T (partialU T φ)) p
          - (partialV T)^[k] (partialV T (partialV T φ)) p :=
      iterate_partialV_sub hs k hφUU hφVV hp
    have eUU : (partialV T)^[k] (partialU T (partialU T φ)) p =
        partialU T (partialU T ((partialV T)^[k] φ)) p :=
      iterate_partialV_partialUU huv k hφ hp
    have eVV : (partialV T)^[k] (partialV T (partialV T φ)) p =
        partialV T (partialV T ((partialV T)^[k] φ)) p := by
      rw [(hcomm.iterate_left k).eq, (hcomm.iterate_left k).eq]
    have hUj : ∀ j ≤ k, (partialV T)^[j] (partialU T φ) p =
        partialU T ((partialV T)^[j] φ) p := by
      intro j hj
      exact (partialU_iterate_partialV_succ huv j
        (hφ.of_le (by exact_mod_cast (by omega : j + 1 ≤ k + 2))) hp).symm
    have hVj : ∀ j, (partialV T)^[j] (partialV T φ) p = partialV T ((partialV T)^[j] φ) p :=
      fun j => congrFun ((hcomm.iterate_left j).eq φ) p
    have eA : (partialV T)^[k] (fun q => a q * partialU T φ q) p =
        ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) *
          ((partialV T)^[ij.1] a p * partialU T ((partialV T)^[ij.2] φ) p) := by
      have h := iterate_dirD_mul (e := ((0 : ℝ), (1 : ℝ))) hs k ha hφUk hp
      refine h.trans (Finset.sum_congr rfl fun ij hij => ?_)
      have hle : ij.2 ≤ k := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
      change (k.choose ij.1 : ℝ) * ((partialV T)^[ij.1] a p *
        (partialV T)^[ij.2] (partialU T φ) p) = _
      rw [hUj ij.2 hle]
    have eBt : (partialV T)^[k] (fun q => b q * partialV T φ q) p =
        ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) *
          ((partialV T)^[ij.1] b p * partialV T ((partialV T)^[ij.2] φ) p) := by
      have h := iterate_dirD_mul (e := ((0 : ℝ), (1 : ℝ))) hs k hb hφVk hp
      refine h.trans (Finset.sum_congr rfl fun ij _ => ?_)
      change (k.choose ij.1 : ℝ) * ((partialV T)^[ij.1] b p *
        (partialV T)^[ij.2] (partialV T φ) p) = _
      rw [hVj ij.2]
    rw [sum_antidiagonal_choose_split k (fun i j =>
      (partialV T)^[i] a p * partialU T ((partialV T)^[j] φ) p)] at eA
    rw [sum_antidiagonal_choose_split k (fun i j =>
      (partialV T)^[i] b p * partialV T ((partialV T)^[j] φ) p)] at eBt
    have hmain := hQk hp
    simp only at hmain
    rw [e1, e2, eB1, eB2, eB3, eUU, eVV, eA, eBt, hUj k le_rfl] at hmain
    simp only [Function.iterate_zero, id_eq] at hmain
    have hsplit : ∑ i ∈ Icc 1 k, (k.choose i : ℝ) *
          ((partialV T)^[i] (fun q => partialV T R q / R q) p
              * partialV T ((partialV T)^[k - i] φ) p
            - (partialV T)^[i] (fun q => partialU T R q / R q) p
              * partialU T ((partialV T)^[k - i] φ) p) =
        ∑ i ∈ Icc 1 k, (k.choose i : ℝ) *
          ((partialV T)^[i] b p * partialV T ((partialV T)^[k - i] φ) p)
        - ∑ i ∈ Icc 1 k, (k.choose i : ℝ) *
          ((partialV T)^[i] a p * partialU T ((partialV T)^[k - i] φ) p) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, (hcoef p hp hρ).1, (hcoef p hp hρ).2]
    have h1 : p.1 * (1 / p.1) = 1 := by field_simp
    have hρ0 : p.1 ≠ 0 := hρ.ne'
    have ha' : partialU T R p / R p = a p := rfl
    have hb' : partialV T R p / R p = b p := rfl
    rw [ha', hb']
    apply mul_left_cancel₀ hρ0
    linear_combination hmain + partialU T ((partialV T)^[k] φ) p * h1
  · refine continuousOn_finsetSum _ fun i hi => ?_
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hψ : ContDiffOn ℝ (i + 1 + 1 : ℕ) ((partialV T)^[k - i] φ) T := by
      have := contDiffOn_iterate_partialV hs (k - i) (i + 1 + 1) (g := φ)
        (by rw [show i + 1 + 1 + (k - i) = k + 2 by omega]; exact hφ)
      exact this
    have hai : ContDiffOn ℝ (0 : ℕ) ((partialV T)^[i] a) T := by
      have := contDiffOn_iterate_partialV hs i (k - i) (g := a)
        (by rw [show k - i + i = k by omega]; exact ha)
      exact this.of_le (by exact_mod_cast Nat.zero_le _)
    have hbi : ContDiffOn ℝ (0 : ℕ) ((partialV T)^[i] b) T := by
      have := contDiffOn_iterate_partialV hs i (k - i) (g := b)
        (by rw [show k - i + i = k by omega]; exact hb)
      exact this.of_le (by exact_mod_cast Nat.zero_le _)
    have hψV : ContinuousOn (partialV T ((partialV T)^[k - i] φ)) T :=
      (hV hψ).continuousOn
    have hψU : ContinuousOn (partialU T ((partialV T)^[k - i] φ)) T :=
      (hU hψ).continuousOn
    exact continuousOn_const.mul ((hbi.continuousOn.mul hψV).sub (hai.continuousOn.mul hψU))
  · -- `ψ_j = F^{(j)}` on `Γ`, by induction
    have hm : ∀ t ∈ Icc u v, ((0 : ℝ), t) ∈ T :=
      fun t ht => ⟨le_rfl, by simpa using ht.1, by simpa using ht.2⟩
    have hI : UniqueDiffOn ℝ (Icc u v) := uniqueDiffOn_Icc huv
    have key : ∀ j ≤ k, ∀ t ∈ Icc u v,
        (partialV T)^[j] φ (0, t) = iteratedDerivWithin j F (Icc u v) t := by
      intro j
      induction j with
      | zero => intro _ t ht; simpa using hφ0 t ht
      | succ j ih =>
          intro hj t ht
          have hψ1 : ContDiffOn ℝ (1 : ℕ) ((partialV T)^[j] φ) T := by
            have := contDiffOn_iterate_partialV hs j 1 (g := φ)
              (hφ.of_le (by exact_mod_cast (by omega : 1 + j ≤ k + 2)))
            exact this
          rw [Function.iterate_succ_apply',
            ← locexJet_trace_derivWithin hI hm (hψ1.differentiableOn (by norm_num)) ht,
            iteratedDerivWithin_succ]
          exact derivWithin_congr (fun s hs' => ih (by omega) s hs') (ih (by omega) t ht)
    exact key k le_rfl
  · intro t ht
    have hφ1' : ContDiffOn ℝ (1 + k : ℕ) (partialU T φ) T := by
      rw [Nat.add_comm]; exact hφU
    have hφk : ContDiffOn ℝ (k + 1 : ℕ) φ T :=
      hφ.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
    rw [partialU_iterate_partialV_succ huv k hφk
      (⟨le_rfl, by simpa using ht.1, by simpa using ht.2⟩ : ((0 : ℝ), t) ∈ T)]
    exact iterate_partialV_centre_zero huv k hφ1' hφ1 t ht

end CriticalCollapse.Locex173
