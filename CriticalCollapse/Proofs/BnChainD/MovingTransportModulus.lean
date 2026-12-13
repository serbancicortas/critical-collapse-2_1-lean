module

public import CriticalCollapse.Proofs.BnChainD.Bulk

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC09-07, transport comparison at the moving faces
. Compare the two characteristic ODEs on their
common interval, then use the bound on the derivative along the
longer characteristic to reach its own endpoint. -/
theorem bnc0907_transport_different_endpoints {t s L K M B δ : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hL : min t s ≤ L)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {y z α β γ ζ : ℝ → ℝ}
    (hy : ∀ x ∈ Icc 0 t, HasDerivWithinAt y (α x*y x+β x) (Icc 0 t) x)
    (hz : ∀ x ∈ Icc 0 s, HasDerivWithinAt z (γ x*z x+ζ x) (Icc 0 s) x)
    (hα : ∀ x ∈ Icc 0 t, |α x| ≤ K)
    (hγ : ∀ x ∈ Icc 0 s, |γ x| ≤ K)
    (hβ : ∀ x ∈ Icc 0 t, |β x| ≤ B)
    (hζ : ∀ x ∈ Icc 0 s, |ζ x| ≤ B)
    (hyb : ∀ x ∈ Icc 0 t, |y x| ≤ M)
    (hzb : ∀ x ∈ Icc 0 s, |z x| ≤ M)
    (hcoef : ∀ x ∈ Icc 0 (min t s), |α x-γ x| ≤ δ)
    (hsource : ∀ x ∈ Icc 0 (min t s), |β x-ζ x| ≤ δ)
    (hinit : |y 0-z 0| ≤ δ) :
    |y t-z s| ≤ gronwallBound δ K (δ*(M+1)) L+(K*M+B)* |t-s| := by
  let w := min t s
  have hw : 0 ≤ w := le_min ht hs
  have hwt : Icc 0 w ⊆ Icc 0 t := Icc_subset_Icc_right (min_le_left _ _)
  have hws : Icc 0 w ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_right _ _)
  have hcompare := bnc0907_transport_difference hK hM hδ
    (show w-(0:ℝ) ≤ L by simpa only [sub_zero] using hL)
    (fun x hx => (hy x (hwt hx)).mono hwt) (fun x hx => (hz x (hws hx)).mono hws)
    (fun x hx => hα x (hwt hx)) (fun x hx => hzb x (hws hx)) hcoef hsource hinit w ⟨hw,le_rfl⟩
  have lipschitz {v A F : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
      (hd : ∀ x ∈ Icc 0 l, HasDerivWithinAt v (A x*v x+F x) (Icc 0 l) x)
      (ha : ∀ x ∈ Icc 0 l, |A x| ≤ K)
      (hb : ∀ x ∈ Icc 0 l, |F x| ≤ B)
      (hv : ∀ x ∈ Icc 0 l, |v x| ≤ M)
      (hwl : w ≤ l) : |v l-v w| ≤ (K*M+B)*(l-w) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := K*M+B) hd (fun x hx => by
        rw [Real.norm_eq_abs]
        calc
          |A x*v x+F x| ≤ |A x| * |v x|+|F x| := by
            simpa only [abs_mul] using abs_add_le (A x*v x) (F x)
          _ ≤ K*M+B := add_le_add
            (mul_le_mul (ha x hx) (hv x hx) (abs_nonneg _) hK) (hb x hx))
      (convex_Icc 0 l) ⟨hw,hwl⟩ ⟨hl,le_rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hwl)] using h
  rcases le_total t s with hts | hst
  · have htail := lipschitz hs hz hγ hζ hzb (min_le_right t s)
    simp only [w,min_eq_left hts] at htail hcompare
    rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact (abs_sub_le _ (z t) _).trans
      (add_le_add hcompare (by rwa [abs_sub_comm]))
  · have htail := lipschitz ht hy hα hβ hyb (min_le_left t s)
    simp only [w,min_eq_right hst] at htail hcompare
    rw [abs_of_nonneg (sub_nonneg.mpr hst),add_comm]
    exact (abs_sub_le _ (y s) _).trans (add_le_add htail hcompare)

/-- Graph node BNC09-07, closed bulk transport.
Uniform size estimates, coefficient and source moduli at equal
characteristic times, and the initial-jet modulus give a modulus for
all endpoint values. The interval length may depend on both the
sequence index and the characteristic. -/
theorem bnc0907_transport_modulus_moving_lengths {L K M B : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B)
    {U : ℕ → Set ℝ} {H : ℕ → ℝ → ℝ} {y α β : ℕ → ℝ → ℝ → ℝ}
    (hH : ∀ k u, u ∈ U k → H k u ≤ L)
    (hODE : ∀ k u, u ∈ U k → ∀ t ∈ Icc 0 (H k u),
      HasDerivWithinAt (y k u) (α k u t*y k u t+β k u t) (Icc 0 (H k u)) t)
    (hbound : ∀ k u, u ∈ U k → ∀ t ∈ Icc 0 (H k u),
      |α k u t| ≤ K ∧ |β k u t| ≤ B ∧ |y k u t| ≤ M)
    (hmod : ∀ δ > 0, ∃ d > 0, ∀ᶠ k in atTop, ∀ u ∈ U k, ∀ v ∈ U k,
      |u-v| < d → |y k u 0-y k v 0| ≤ δ ∧
      ∀ t ∈ Icc 0 (min (H k u) (H k v)),
        |α k u t-α k v t| ≤ δ ∧ |β k u t-β k v t| ≤ δ) :
    ∀ ε > 0, ∃ d > 0, ∀ᶠ k in atTop, ∀ p q : ℝ × ℝ,
      p.1 ∈ U k → q.1 ∈ U k → p.2 ∈ Icc 0 (H k p.1) → q.2 ∈ Icc 0 (H k q.1) →
      dist p q < d → |y k p.1 p.2-y k q.1 q.2| < ε := by
  intro ε hε
  let G := fun δ : ℝ => gronwallBound δ K (δ*(M+1)) L
  have hc : ContinuousAt G 0 := by
    unfold G gronwallBound
    split_ifs <;> fun_prop
  have hzero : G 0 = 0 := by
    simp only [G,zero_mul,gronwallBound_ε0_δ0]
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp
    (hc.eventually (eventually_lt_nhds (hzero ▸ half_pos hε)))
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hG : G δ < ε/2 := hsmall (by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ] using half_lt_self hr)
  obtain ⟨d,hd,htail⟩ := hmod δ hδ
  let A := K*M+B
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hK hM) hB
  let e := ε/(2*(A+1))
  have he : 0 < e := by positivity
  refine ⟨min d e,lt_min hd he,?_⟩
  filter_upwards [htail] with k hk p q hp hq htp htq hdist
  obtain ⟨hu,ht⟩ := max_lt_iff.mp
    (show max |p.1-q.1| |p.2-q.2| < min d e by
      simpa only [Prod.dist_eq,Real.dist_eq] using hdist)
  obtain ⟨hi,hdiff⟩ := hk p.1 hp q.1 hq (hu.trans_le (min_le_left _ _))
  have sub {t : ℝ} (h : t ∈ Icc 0 (min p.2 q.2)) :
      t ∈ Icc 0 (min (H k p.1) (H k q.1)) :=
    ⟨h.1,h.2.trans (min_le_min htp.2 htq.2)⟩
  have htbound : A* |p.2-q.2| < ε/2 := by
    have ht' := ht.trans_le (min_le_right d e)
    calc
      A* |p.2-q.2| ≤ (A+1)* |p.2-q.2| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (A+1)*e := mul_lt_mul_of_pos_left ht' (by positivity)
      _ = ε/2 := by dsimp [e]; field_simp
  apply (bnc0907_transport_different_endpoints htp.1 htq.1
    ((min_le_left _ _).trans (htp.2.trans (hH k p.1 hp))) hK hM hδ.le
    (fun t h => (hODE k p.1 hp t (Icc_subset_Icc_right htp.2 h)).mono
      (Icc_subset_Icc_right htp.2))
    (fun t h => (hODE k q.1 hq t (Icc_subset_Icc_right htq.2 h)).mono
      (Icc_subset_Icc_right htq.2))
    (fun t h => (hbound k p.1 hp t (Icc_subset_Icc_right htp.2 h)).1)
    (fun t h => (hbound k q.1 hq t (Icc_subset_Icc_right htq.2 h)).1)
    (fun t h => (hbound k p.1 hp t (Icc_subset_Icc_right htp.2 h)).2.1)
    (fun t h => (hbound k q.1 hq t (Icc_subset_Icc_right htq.2 h)).2.1)
    (fun t h => (hbound k p.1 hp t (Icc_subset_Icc_right htp.2 h)).2.2)
    (fun t h => (hbound k q.1 hq t (Icc_subset_Icc_right htq.2 h)).2.2)
    (fun t h => (hdiff t (sub h)).1) (fun t h => (hdiff t (sub h)).2) hi).trans_lt
  exact (add_lt_add hG htbound).trans_eq (add_halves ε)

end CriticalCollapse.BnChainD
