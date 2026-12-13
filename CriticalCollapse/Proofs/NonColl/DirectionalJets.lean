module

public import CriticalCollapse.Proofs.NonColl.JetTable
public import CriticalCollapse.Proofs.LocexLean.JetCalculus
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Finset Loc4 Loc4b LocexLean

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BRANCH-NEGATIVE section 3.4): differentiation of an affine cone trace
equals iteration of its actual within-domain directional derivative.
The interval may contain its one-sided vertex. -/
theorem nonCollapsingData_affineTraceJets
    {D : Set (ℝ × ℝ)} {I : Set ℝ} (hD : UniqueDiffOn ℝ D)
    (hI : UniqueDiffOn ℝ I) (p e : ℝ × ℝ)
    (hm : MapsTo (fun t : ℝ => p + t • e) I D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    ∀ t ∈ I, iteratedDerivWithin n (fun s : ℝ => f (p+s • e)) I t =
      ((dirD D e)^[n] f) (p+t • e) := by
  induction n generalizing f with
  | zero => intro t ht; rfl
  | succ n ih =>
    have heq : EqOn (derivWithin (fun s : ℝ => f (p+s • e)) I)
        (fun s : ℝ => dirD D e f (p+s • e)) I := by
      intro t ht
      have hline : HasDerivWithinAt (fun s : ℝ => p+s • e) e I t := by
        simpa using ((hasDerivWithinAt_id t I).smul_const e).const_add p
      exact ((hf.differentiableOn (by simp) _ (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
        t hline hm).derivWithin (hI t ht)
    intro t ht
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr heq ht,
      Function.iterate_succ_apply]
    exact ih (contDiffOn_dirD hD hf) t ht

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BRANCH-NEGATIVE section 3.4): scaling the outgoing direction scales
its kth within-domain derivative by the kth power of that scalar. -/
theorem nonCollapsingData_scaledDirectionJets
    {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (a : ℝ) (e : ℝ × ℝ) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f D) :
    EqOn ((dirD D (a • e))^[n] f)
      (fun p => a^n * ((dirD D e)^[n] f) p) D := by
  induction n generalizing f with
  | zero => intro p hp; simp
  | succ n ih =>
    have he : EqOn (dirD D (a • e) f) (fun p => a * dirD D e f p) D := by
      intro p hp
      simp [dirD]
    have hd := contDiffOn_dirD (e := e) hD hf
    have hc := iterate_dirD_sum (e := a • e) hD ({0} : Finset ℕ) (fun _ => a) n
      (u := fun _ => dirD D e f) (fun _ _ => hd)
    intro p hp
    rw [Function.iterate_succ_apply,iterate_dirD_congr n he hp]
    have hh := hc hp
    simp only [sum_singleton] at hh
    rw [hh,ih hd hp,Function.iterate_succ_apply]
    simp [pow_succ,mul_assoc,mul_comm]

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BRANCH-NEGATIVE section 3.4): the binomial conversion from radial and
temporal derivatives to the outgoing direction is valid on the actual
closed domain. Schwarz commutation is proved from finite regularity. -/
theorem nonCollapsingData_binomialDirectionJets
    {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hint : D ⊆ closure (interior D)) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f D) :
    EqOn ((dirD D (1,1))^[n] f)
      (fun p => ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
        ((partialV D)^[ij.2] ((partialU D)^[ij.1] f)) p) D := by
  induction n generalizing f with
  | zero => intro p hp; simp
  | succ n ih =>
    have hU : ContDiffOn ℝ n (partialU D f) D := contDiffOn_dirD (e := (1,0)) hD hf
    have hV : ContDiffOn ℝ n (partialV D f) D := contDiffOn_dirD (e := (0,1)) hD hf
    have he : EqOn (dirD D (1,1) f) (fun p => partialU D f p + partialV D f p) D := by
      intro p hp
      change fderivWithin ℝ f D p (1,1) =
        fderivWithin ℝ f D p (1,0) + fderivWithin ℝ f D p (0,1)
      simpa using map_add (fderivWithin ℝ f D p) (1,0) (0,1)
    intro p hp
    rw [Function.iterate_succ_apply,iterate_dirD_congr n he hp,
      iterate_dirD_add hD n hU hV hp]
    dsimp only
    rw [ih hU hp,ih hV hp]
    have hcomm (ij : ℕ × ℕ) (hij : ij ∈ antidiagonal n) :
        ((partialV D)^[ij.2] ((partialU D)^[ij.1] (partialV D f))) p =
          ((partialV D)^[ij.2+1] ((partialU D)^[ij.1] f)) p := by
      have hij' : ij.1+ij.2 = n := by simpa using hij
      rw [Calc.iterate_partialV_congr ij.2
        (GGGou2.iterate_partialU_partialV_comm hD hint ij.1
          (hf.of_le (by exact_mod_cast (show ij.1+1 ≤ n+1 by omega)))) hp,
        Function.iterate_succ_apply]
    have hkey := Finset.sum_antidiagonal_choose_succ_mul (R := ℝ)
      (fun i j => ((partialV D)^[j] ((partialU D)^[i] f)) p) n
    rw [hkey]
    conv_rhs => rw [add_comm]
    apply congrArg₂ (fun a b : ℝ => a+b)
    · apply sum_congr rfl
      intro ij hij
      have hij' : ij.1+ij.2 = n := by simpa using hij
      rw [Nat.choose_symm_of_eq_add hij'.symm,Function.iterate_succ_apply]
    · apply sum_congr rfl
      intro ij hij
      rw [hcomm ij hij]

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BRANCH-NEGATIVE section 3.4): every temporal derivative of a radial
centre jet is the corresponding actual mixed within-domain derivative. -/
theorem nonCollapsingData_temporalCentreJets
    {D : Set (ℝ × ℝ)} {I : Set ℝ} (hD : UniqueDiffOn ℝ D)
    (hI : UniqueDiffOn ℝ I) (hm : ∀ t ∈ I, (0,t) ∈ D)
    (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (i+j : ℕ) f D) :
    ∀ t ∈ I, iteratedDerivWithin j (centreJet D f i) I t =
      ((partialV D)^[j] ((partialU D)^[i] f)) (0,t) := by
  have hg : ContDiffOn ℝ j ((partialU D)^[i] f) D :=
    contDiffOn_iterate_dirD (e := (1,0)) hD i j (by simpa [Nat.add_comm] using hf)
  have H := nonCollapsingData_affineTraceJets hD hI (0,0) (0,1)
    (by simpa [MapsTo] using hm) j hg
  change ∀ t ∈ I, iteratedDerivWithin j (fun s => ((partialU D)^[i] f) (0,s)) I t = _
  simpa [← partialV_eq_dirD] using H

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06 binomial formula): the actual kth outgoing cone derivative at
the vertex equals the source centre-jet formula. The cone is expressed
in radial/time coordinates by h -> (h/2,t+h/2). No equality of
formal and actual outgoing jets is assumed. -/
theorem nonCollapsingData_outgoingTraceJets
    {D : Set (ℝ × ℝ)} {I J : Set ℝ} (hD : UniqueDiffOn ℝ D)
    (hint : D ⊆ closure (interior D))
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hcentre : ∀ t ∈ I, (0,t) ∈ D) {t : ℝ} (ht : t ∈ I)
    (hvertex : (0:ℝ) ∈ J)
    (hcone : MapsTo (fun h : ℝ => (h/2,t+h/2)) J D)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    iteratedDerivWithin n (fun h : ℝ => f (h/2,t+h/2)) J 0 =
      outgoingCentreJet I (centreJet D f) n t := by
  have he : (fun h : ℝ => (0,t)+h • (1/2,1/2)) =
      (fun h : ℝ => (h/2,t+h/2)) := by
    funext h
    ext <;> simp [div_eq_mul_inv]
  have H := nonCollapsingData_affineTraceJets hD hJ (0,t) (1/2,1/2)
    (by rwa [he]) n hf 0 hvertex
  simp only [show ∀ h : ℝ, (0,t)+h • (1/2,1/2) = (h/2,t+h/2) from
    fun h => congrFun he h,add_zero,zero_smul] at H
  have hs := nonCollapsingData_scaledDirectionJets hD (1/2) (1,1) n hf (hcentre t ht)
  have hb := nonCollapsingData_binomialDirectionJets hD hint n hf (hcentre t ht)
  have hvec : (1/2:ℝ) • ((1,1) : ℝ × ℝ) = (1/2,1/2) := by simp
  rw [hvec] at hs
  rw [H,hs]
  dsimp only
  rw [hb]
  dsimp only
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold outgoingCentreJet
  have hp : (1/2:ℝ)^n = ((2:ℝ)^n)⁻¹ := by simp [one_div,inv_pow]
  rw [hp]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [nonCollapsingData_temporalCentreJets hD hI hcentre k (n-k)
    (by simpa [Nat.add_sub_of_le hk'] using hf) t ht]

end CriticalCollapse.NonColl
