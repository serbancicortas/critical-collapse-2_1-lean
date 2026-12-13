module

public import CriticalCollapse.Proofs.ExtOwnerA.RenormalizedJets
public import CriticalCollapse.Proofs.ExtOwnerA.TopAlgebra
public import CriticalCollapse.Proofs.Ext252.RenormalizedPhi
public import CriticalCollapse.Proofs.P51x289.TopTransport

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P53G-PSI, integrating factor identity (P52-GAPS L213–215):
for positive radius the classical product derivative is exactly the
source top transport operator. -/
theorem sqrt_transport_identity {I : Set ℝ} {u : ℝ} {r g : ℝ → ℝ} {dr dg : ℝ}
    (hI : UniqueDiffWithinAt ℝ I u) (hr : 0 < r u)
    (hdr : HasDerivWithinAt r dr I u) (hdg : HasDerivWithinAt g dg I u) :
    (2/Real.sqrt (r u))*derivWithin (fun s => Real.sqrt (r s)*g s) I u =
      2*dg+(dr/r u)*g u := by
  have hs : 0 < Real.sqrt (r u) := Real.sqrt_pos.mpr hr
  have hd := ((hdr.sqrt hr.ne').mul hdg).derivWithin hI
  change derivWithin (fun s => Real.sqrt (r s)*g s) I u = _ at hd
  rw [hd]
  field_simp [hr.ne',hs.ne']
  nlinarith only [Real.sq_sqrt hr.le,
    congrArg (fun z : ℝ => z*dg) (Real.sq_sqrt hr.le),
    congrArg (fun z : ℝ => z*(dr*g u)) (Real.sq_sqrt hr.le)]

/-- Graph node P53G-PSI, quantitative transport step (P52-GAPS L206–217):
the actual renormalized scalar, its lower jets and its source residual
give the top bound with the weak exponent. The classical top derivative
and zero outgoing trace follow internally from the PDE and Taylor data.
This is an analytic helper; its bounds are instantiated from the source
predecessors in the family export. -/
theorem renormalized_top_of_bounds (k : ℕ) (w L P A : ℝ)
    (hk : 2 ≤ k) (hw : 1 ≤ w) (hL : 0 ≤ L) (hP : 0 ≤ P) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T Λ δ : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
      (c : ℕ → ℝ → ℝ),
    a < b → b < 0 → |a| ≤ 1 → 0 < T → 1 ≤ δ → δ ≤ w →
    let D := Icc a b ×ˢ Icc 0 T
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ p ∈ D, |p.1|/4 ≤ r p ∧ r p ≤ |p.1|) →
    (∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a b)) →
    (∀ u ∈ Icc a b, ∀ j ≤ k, ((partialV D)^[j] φ) (u,0) = c j u) →
    (∀ V ∈ Icc 0 T, φ (b,V) = Ode.taylorPoly k (fun j => c j b) V) →
    (∀ p ∈ D,
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun q => Real.log (r q))) p| ≤ L*|p.1|^((j:ℝ)*w)) ∧
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] (fun q => Real.log (r q))) p| ≤ L*|p.1|^((j:ℝ)*w-1))) →
    (∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] ψ) p| ≤ P*p.2*|p.1|^(((j:ℝ)+1)*w)) →
    (∀ p ∈ D, ∀ j ≤ k-1,
      |Cm232.mixedV (Icc a b) D j ψ p| ≤ P*p.2*|p.1|^(((j:ℝ)+1)*w-1)) →
    (∀ p ∈ D, |Cm232.renormalizedForcing (Icc a b) D r ψ (k-1) p| ≤
      A*p.2*|p.1|^((k:ℝ)*w+δ-1)) →
    (∀ p ∈ D, |((partialV D)^[k] ψ) p| ≤ C*p.2*|p.1|^((k:ℝ)*w+δ)) ∧
    (∀ p ∈ D,
      (2/Real.sqrt (r p))*derivWithin
        (fun u => Real.sqrt (r (u,p.2))*((partialV D)^[k] ψ) (u,p.2)) (Icc a b) p.1 =
        2*Cm232.mixedV (Icc a b) D k ψ p+
          (partialU D r p/r p)*((partialV D)^[k] ψ) p) ∧
    (∀ V ∈ Icc 0 T, ((partialV D)^[k] ψ) (b,V) = 0) ∧
    (∀ p ∈ D, |p.1|/4 ≤ r p) := by
  let S := ∑ j ∈ Finset.Icc 1 (k-1), (Nat.choose (k-1) j:ℝ)
  let M := L*P+S*L*(P+P)+A
  have hM : 0 ≤ M := by dsimp [M,S]; positivity
  refine ⟨M+1,by linarith,?_⟩
  intro a b T Λ δ Ω r φ c hab hb ha1 hT hδ hδw
  dsimp only
  intro hs hrange hc hjets hedge hcoeff hn hm hF
  let D := Icc a b ×ˢ Icc 0 T
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  have hr : ∀ p ∈ D, 0 < r p := fun p hp =>
    (div_pos (abs_pos.mpr (hp.1.2.trans_lt hb).ne) (by norm_num)).trans_le (hrange p hp).1
  have hcalc := ExtOwnerA.renormalized_scalar_jet_calculus hab hT hs hr c hc hjets hedge
  have hki : k-1+1 = k := by omega
  have hcast : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast hki
  have hres : ∀ p ∈ D,
      |2*Cm232.mixedV (Icc a b) D k ψ p+
        (partialU D r p/r p)*((partialV D)^[k] ψ) p| ≤ M*p.2*|p.1|^((k:ℝ)*w+δ-1) := by
    intro p hp
    have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
    have hx1 : |p.1| ≤ 1 := by
      rw [abs_of_neg (hp.1.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
      linarith [hp.1.1]
    have hlow (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k-1) :
        |((partialV D)^[j] ψ) p| ≤ (P*p.2*|p.1|^δ)*|p.1|^((j:ℝ)*w) := by
      have hpw : |p.1|^(((j:ℝ)+1)*w) ≤ |p.1|^(δ+(j:ℝ)*w) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
      have hh := (hn p hp j hj hjk).trans (mul_le_mul_of_nonneg_left hpw (mul_nonneg hP hp.2.1))
      convert hh using 1
      rw [mul_assoc,← Real.rpow_add hx]
    have hmix (j : ℕ) (hj : j ≤ k-1) :
        |Cm232.mixedV (Icc a b) D j ψ p| ≤ (P*p.2*|p.1|^δ)*|p.1|^((j:ℝ)*w-1) := by
      have hpw : |p.1|^(((j:ℝ)+1)*w-1) ≤ |p.1|^(δ+((j:ℝ)*w-1)) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
      have hh := (hm p hp j hj).trans (mul_le_mul_of_nonneg_left hpw (mul_nonneg hP hp.2.1))
      convert hh using 1
      rw [mul_assoc,← Real.rpow_add hx]
    have hlog := Cm232.log_coefficients hs.2.1
      (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
    have hbound := ExtOwnerA.scalar_top_residual_bound (k-1)
      (R := 2*Cm232.mixedV (Icc a b) D k ψ p+
        (partialU D r p/r p)*((partialV D)^[k] ψ) p-
          Cm232.renormalizedForcing (Icc a b) D r ψ (k-1) p)
      (fun j => ((partialV D)^[j] ψ) p)
      (fun j => Cm232.mixedV (Icc a b) D j ψ p)
      (fun j => partialU D ((partialV D)^[j] (fun q => Real.log (r q))) p)
      (fun j => ((partialV D)^[j] (fun q => Real.log (r q))) p)
      (b := partialV D r p/r p) hx hL
      (by rw [← hlog.2]; simpa using (hcoeff p hp).1 1 (by omega) (by omega))
      hlow hmix
      (fun j hj => (hcoeff p hp).2 j (Finset.mem_Icc.mp hj).2)
      (fun j hj => by simpa only [Nat.cast_add,Nat.cast_one] using
        (hcoeff p hp).1 (j+1) (by omega) (by have := (Finset.mem_Icc.mp hj).2; omega))
      (by
        unfold Cm232.renormalizedForcing
        rw [hki,Ext252.waveCommutator_eq_sum_Icc]
        ring)
    rw [hcast] at hbound
    have hweight : (L*(P*p.2*|p.1|^δ)+S*L*(P*p.2*|p.1|^δ+P*p.2*|p.1|^δ))*|p.1|^((k:ℝ)*w-1) =
        (L*P+S*L*(P+P))*p.2*|p.1|^((k:ℝ)*w+δ-1) := by
      rw [show (k:ℝ)*w+δ-1 = δ+((k:ℝ)*w-1) by ring,Real.rpow_add hx]
      ring
    change _ ≤ (L*(P*p.2*|p.1|^δ)+S*L*(P*p.2*|p.1|^δ+P*p.2*|p.1|^δ))*|p.1|^((k:ℝ)*w-1) at hbound
    rw [hweight] at hbound
    have hh := abs_add_le (2*Cm232.mixedV (Icc a b) D k ψ p+
      (partialU D r p/r p)*((partialV D)^[k] ψ) p-Cm232.renormalizedForcing (Icc a b) D r ψ (k-1) p)
      (Cm232.renormalizedForcing (Icc a b) D r ψ (k-1) p)
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add hbound (hF p hp)).trans_eq (by dsimp [M]; ring))
  have hid (p : ℝ × ℝ) (hp : p ∈ D) := sqrt_transport_identity
    (uniqueDiffOn_Icc hab p.1 hp.1) (hr p hp)
    (Calc.hasDerivWithinAt_slice_partialU hp.2
      (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) p hp))
    (hcalc.2.2.1 p.1 hp.1 p.2 hp.2 k le_rfl)
  refine ⟨?_,hid,(fun V hV => hcalc.2.2.2.2.2 V hV k le_rfl),fun p hp => (hrange p hp).1⟩
  intro p hp
  have hsub : Icc p.1 b ⊆ Icc a b := Icc_subset_Icc hp.1.1 le_rfl
  have hq : 1 ≤ (k:ℝ)*w+δ := by
    have hk' : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    nlinarith
  have ht := P51x289.radius_transport_bound hp.1.2 hb (mul_nonneg hM hp.2.1) hq
    (r := fun u => r (u,p.2)) (dr := fun u => partialU D r (u,p.2))
    (g := fun u => ((partialV D)^[k] ψ) (u,p.2))
    (dg := fun u => Cm232.mixedV (Icc a b) D k ψ (u,p.2))
    (f := fun u => 2*Cm232.mixedV (Icc a b) D k ψ (u,p.2)+
      (partialU D r (u,p.2)/r (u,p.2))*((partialV D)^[k] ψ) (u,p.2))
    (fun u hu => (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
        (u,p.2) ⟨hsub hu,hp.2⟩)).mono hsub)
    (fun u hu => (hcalc.2.2.1 u (hsub hu) p.2 hp.2 k le_rfl).mono hsub)
    (fun u hu => (hrange (u,p.2) ⟨hsub hu,hp.2⟩).1)
    (fun u hu => (hrange (u,p.2) ⟨hsub hu,hp.2⟩).2)
    (fun u hu => hres (u,p.2) ⟨hsub hu,hp.2⟩)
    (fun _ _ => rfl)
  rw [hcalc.2.2.2.2.2 p.2 hp.2 k le_rfl,abs_zero,mul_zero,zero_add] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ M+1) hp.2.1) (by positivity))

end CriticalCollapse.ExtOwnerC
