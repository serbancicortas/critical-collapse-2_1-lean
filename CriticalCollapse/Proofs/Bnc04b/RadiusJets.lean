module

public import CriticalCollapse.Proofs.Ode.RadiusOde
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import CriticalCollapse.Proofs.Ode4.BN08ThirdMatching
public import CriticalCollapse.Proofs.GGGou2.Identities
public import CriticalCollapse.Proofs.Bnc04.Transport

@[expose] public section

namespace CriticalCollapse.Bnc04b

open Set Ode4 Calc

/-- Equality of one-sided jets through order `n` at a common endpoint, with each
function differentiated within its own domain. This is the corner matching in
`main-2026-12-04.tex` L1954–1964 and L1981. -/
def JetsAgree (s t : Set ℝ) (x : ℝ) (n : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ j ≤ n, iteratedDerivWithin j f s x = iteratedDerivWithin j g t x

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): matching one-sided jets is preserved by products. -/
theorem auxiliaryJets_mul {s t : Set ℝ} {x : ℝ} {n : ℕ} {f g F G : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hxs : x ∈ s) (hxt : x ∈ t)
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (hF : ContDiffOn ℝ n F t) (hG : ContDiffOn ℝ n G t)
    (heF : JetsAgree s t x n f F) (heG : JetsAgree s t x n g G) :
    JetsAgree s t x n (f * g) (F * G) := by
  intro j hj
  have hle : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  rw [iteratedDerivWithin_mul hxs hs (hf.of_le hle x hxs) (hg.of_le hle x hxs),
    iteratedDerivWithin_mul hxt ht (hF.of_le hle x hxt) (hG.of_le hle x hxt)]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [heF i (hij.trans hj), heG (j-i) ((Nat.sub_le j i).trans hj)]

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2017–2023, L1981): matching jets is preserved by addition. -/
theorem auxiliaryJets_add {s t : Set ℝ} {x : ℝ} {n : ℕ} {f g F G : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hxs : x ∈ s) (hxt : x ∈ t)
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (hF : ContDiffOn ℝ n F t) (hG : ContDiffOn ℝ n G t)
    (heF : JetsAgree s t x n f F) (heG : JetsAgree s t x n g G) :
    JetsAgree s t x n (f + g) (F + G) := by
  intro j hj
  have hle : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  rw [iteratedDerivWithin_add hxs hs (hf.of_le hle x hxs) (hg.of_le hle x hxs),
    iteratedDerivWithin_add hxt ht (hF.of_le hle x hxt) (hG.of_le hle x hxt),
    heF j hj, heG j hj]

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2017–2023, L1981): differentiating matching jets shifts the order by one. -/
theorem auxiliaryJets_deriv {s t : Set ℝ} {x : ℝ} {n : ℕ} {f F : ℝ → ℝ}
    (h : JetsAgree s t x (n+1) f F) :
    JetsAgree s t x n (derivWithin f s) (derivWithin F t) := by
  intro j hj
  rw [← iteratedDerivWithin_succ', ← iteratedDerivWithin_succ']
  exact h (j+1) (by omega)

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2013–2015, L1981): the degree-k Taylor data have exactly their
prescribed derivatives at zero, including one-sided derivatives. -/
theorem auxiliaryVanishingJets_taylorInitial {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (h0 : (0 : ℝ) ∈ s) (k : ℕ) (c : ℕ → ℝ) {j : ℕ} (hj : j ≤ k) :
    iteratedDerivWithin j (Ode.taylorPoly k c) s 0 = c j := by
  rw [iteratedDerivWithin_eq_iteratedDeriv hs
    ((Ode.contDiff_taylorPoly k c).of_le (by simp)).contDiffAt h0]
  unfold Ode.taylorPoly
  rw [iteratedDeriv_fun_sum (fun i hi => by fun_prop)]
  have hterm (i : ℕ) : iteratedDeriv j (fun V : ℝ => c i * V ^ i / (i.factorial : ℝ)) 0 =
      if j = i then c i else 0 := by
    have he : (fun V : ℝ => c i * V ^ i / (i.factorial : ℝ)) =
        fun V => (c i / (i.factorial : ℝ)) * V ^ i := by funext V; ring
    rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with h
    · simp [Nat.factorial_ne_zero]
    · simp
  simp_rw [hterm]
  simp [Finset.mem_range, hj]

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2017–2023, L1981): the radius ODE determines all initial radius jets
through order `k+1` from the scalar/log-lapse jets through order `k` and the
two prescribed radius initial values. The two domains can lie on opposite
sides of the endpoint. All differentiability is within the respective domain. -/
theorem auxiliaryVanishingJets_radiusInitial
    {s t : Set ℝ} {x : ℝ} {k : ℕ} {r R ω W φ Φ : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hxs : x ∈ s) (hxt : x ∈ t)
    (hr : ContDiffOn ℝ (k+1 : ℕ) r s) (hR : ContDiffOn ℝ (k+1 : ℕ) R t)
    (hω : ContDiffOn ℝ k ω s) (hW : ContDiffOn ℝ k W t)
    (hφ : ContDiffOn ℝ k φ s) (hΦ : ContDiffOn ℝ k Φ t)
    (heω : JetsAgree s t x k ω W) (heφ : JetsAgree s t x k φ Φ)
    (hr0 : r x = R x) (hr1 : derivWithin r s x = derivWithin R t x)
    (heqr : EqOn (derivWithin (derivWithin r s) s)
      (fun v => derivWithin ω s v * derivWithin r s v -
        r v * (derivWithin φ s v) ^ 2) s)
    (heqR : EqOn (derivWithin (derivWithin R t) t)
      (fun v => derivWithin W t v * derivWithin R t v -
        R v * (derivWithin Φ t v) ^ 2) t) :
    JetsAgree s t x (k+1) r R := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases m with _ | _ | n
    · simpa using hr0
    · simpa only [Nat.zero_add, iteratedDerivWithin_one] using hr1
    have hnk : n + 1 ≤ k := by omega
    have hn1 : (n+1 : ℕ) ≤ k+1 := by omega
    have hrn : ContDiffOn ℝ n r s := hr.of_le (by exact_mod_cast (show n ≤ k+1 by omega))
    have hRn : ContDiffOn ℝ n R t := hR.of_le (by exact_mod_cast (show n ≤ k+1 by omega))
    have hrd : ContDiffOn ℝ n (derivWithin r s) s :=
      hr.derivWithin hs (by exact_mod_cast hn1)
    have hRd : ContDiffOn ℝ n (derivWithin R t) t :=
      hR.derivWithin ht (by exact_mod_cast hn1)
    have hωd : ContDiffOn ℝ n (derivWithin ω s) s :=
      hω.derivWithin hs (by exact_mod_cast hnk)
    have hWd : ContDiffOn ℝ n (derivWithin W t) t :=
      hW.derivWithin ht (by exact_mod_cast hnk)
    have hφd : ContDiffOn ℝ n (derivWithin φ s) s :=
      hφ.derivWithin hs (by exact_mod_cast hnk)
    have hΦd : ContDiffOn ℝ n (derivWithin Φ t) t :=
      hΦ.derivWithin ht (by exact_mod_cast hnk)
    have er : JetsAgree s t x n r R := fun j hj => ih j (by omega) (by omega)
    have erd : JetsAgree s t x n (derivWithin r s) (derivWithin R t) :=
      auxiliaryJets_deriv (fun j hj => ih j (by omega) (by omega))
    have eωd : JetsAgree s t x n (derivWithin ω s) (derivWithin W t) :=
      auxiliaryJets_deriv (fun j hj => heω j (hj.trans hnk))
    have eφd : JetsAgree s t x n (derivWithin φ s) (derivWithin Φ t) :=
      auxiliaryJets_deriv (fun j hj => heφ j (hj.trans hnk))
    have efirst := auxiliaryJets_mul hs ht hxs hxt hωd hrd hWd hRd eωd erd
    have esquare := auxiliaryJets_mul hs ht hxs hxt hφd hφd hΦd hΦd eφd eφd
    have esecond := auxiliaryJets_mul hs ht hxs hxt hrn (hφd.mul hφd)
      hRn (hΦd.mul hΦd) er esquare
    simp only [iteratedDerivWithin_succ']
    rw [iteratedDerivWithin_congr heqr hxs, iteratedDerivWithin_congr heqR hxt]
    simp only [pow_two]
    change iteratedDerivWithin n
      ((derivWithin ω s * derivWithin r s) - r * (derivWithin φ s * derivWithin φ s)) s x =
      iteratedDerivWithin n
      ((derivWithin W t * derivWithin R t) - R * (derivWithin Φ t * derivWithin Φ t)) t x
    rw [iteratedDerivWithin_sub (f := derivWithin ω s * derivWithin r s)
        (g := r * (derivWithin φ s * derivWithin φ s)) hxs hs ((hωd.mul hrd) x hxs)
        ((hrn.mul (hφd.mul hφd)) x hxs),
      iteratedDerivWithin_sub (f := derivWithin W t * derivWithin R t)
        (g := R * (derivWithin Φ t * derivWithin Φ t)) hxt ht ((hWd.mul hRd) x hxt)
        ((hRn.mul (hΦd.mul hΦd)) x hxt)]
    exact congrArg₂ (fun a b : ℝ => a - b) (efirst n le_rfl) (esecond n le_rfl)

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2013–2023, L1981), complete outgoing-data corner step:
Taylor scalar/log-lapse data and the two radius initial values imply matching
jets through exactly the orders claimed by the source. The radius equations
are the outgoing-data ODE and background Raychaudhuri equation, respectively.
The PDE-to-trace identification and propagation along u are separate steps. -/
theorem auxiliaryVanishingJets_initial
    {s t : Set ℝ} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (h0s : (0 : ℝ) ∈ s) (h0t : (0 : ℝ) ∈ t) (k : ℕ)
    {r R ω φ : ℝ → ℝ}
    (hr : ContDiffOn ℝ (k+1 : ℕ) r s) (hR : ContDiffOn ℝ (k+1 : ℕ) R t)
    (hω : ContDiffOn ℝ k ω s) (hφ : ContDiffOn ℝ k φ s)
    (hr0 : R 0 = r 0) (hr1 : derivWithin R t 0 = derivWithin r s 0)
    (heqr : EqOn (derivWithin (derivWithin r s) s)
      (fun v => derivWithin ω s v * derivWithin r s v -
        r v * (derivWithin φ s v) ^ 2) s)
    (heqR : EqOn (derivWithin (derivWithin R t) t)
      (fun v => derivWithin (Ode.taylorPoly k (fun j => iteratedDerivWithin j ω s 0)) t v *
        derivWithin R t v - R v *
        (derivWithin (Ode.taylorPoly k (fun j => iteratedDerivWithin j φ s 0)) t v) ^ 2) t) :
    JetsAgree t s 0 (k+1) R r ∧
    JetsAgree t s 0 k (Ode.taylorPoly k (fun j => iteratedDerivWithin j ω s 0)) ω ∧
    JetsAgree t s 0 k (Ode.taylorPoly k (fun j => iteratedDerivWithin j φ s 0)) φ := by
  have eω : JetsAgree t s 0 k (Ode.taylorPoly k (fun j => iteratedDerivWithin j ω s 0)) ω :=
    fun j hj => auxiliaryVanishingJets_taylorInitial ht h0t k _ hj
  have eφ : JetsAgree t s 0 k (Ode.taylorPoly k (fun j => iteratedDerivWithin j φ s 0)) φ :=
    fun j hj => auxiliaryVanishingJets_taylorInitial ht h0t k _ hj
  refine ⟨?_, eω, eφ⟩
  exact auxiliaryVanishingJets_radiusInitial ht hs h0t h0s hR hr
    ((Ode.contDiff_taylorPoly k _).of_le (by simp)).contDiffOn hω
    ((Ode.contDiff_taylorPoly k _).of_le (by simp)).contDiffOn hφ
    eω eφ hr0 hr1 heqR heqr

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2013–2023, L1971–1973, L1981), k=3 specialization: Taylor outgoing
scalar/log-lapse data and the prescribed first radius jet imply the complete
claimed jet agreement along V=0. The frozen solution constraints determine
radius jets 2–4; the landed differentiated PDE transport propagates jets 1–3.
`NullInterface` records the two source solutions, their domains and common
characteristic values. No transport or higher-radius matching is assumed. -/
theorem auxiliaryVanishingJets_k3 {Λ : ℝ} (N : Ode4.NullInterface Λ)
    (hzero : N.x0 = 0)
    (hTaylorφ : EqOn (fun v => N.left.φ (N.b,v))
      (Ode.taylorPoly 3 (fun j => iteratedDerivWithin j
        (fun v => N.right.φ (N.b,v)) N.K 0)) N.J)
    (hTaylorω : EqOn (fun v => Real.log (N.left.Ω2 (N.b,v)))
      (Ode.taylorPoly 3 (fun j => iteratedDerivWithin j
        (fun v => Real.log (N.right.Ω2 (N.b,v))) N.K 0)) N.J)
    (hinitR : partialV (Icc N.a N.b ×ˢ N.J) N.left.r (N.b,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (N.b,N.x0)) :
    ∀ u ∈ Icc N.a N.b,
      (∀ j ≤ 4, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.r) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.r) (u,N.x0)) ∧
      (∀ j ≤ 3, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
        (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j]
        (fun p => Real.log (N.right.Ω2 p))) (u,N.x0)) ∧
      (∀ j ≤ 3, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (u,N.x0)) := by
  let DL := Icc N.a N.b ×ˢ N.J
  let DR := Icc N.a N.b ×ˢ N.K
  let VL := partialV DL
  let VR := partialV DR
  let ωL := fun p => Real.log (N.left.Ω2 p)
  let ωR := fun p => Real.log (N.right.Ω2 p)
  have hb : N.b ∈ Icc N.a N.b := ⟨N.ab.le, le_rfl⟩
  have hpL : (N.b,N.x0) ∈ DL := ⟨hb, N.memJ⟩
  have hpR : (N.b,N.x0) ∈ DR := ⟨hb, N.memK⟩
  have hJL : UniqueDiffOn ℝ N.J := Calc.uniqueDiffOn_of_ordConnected N.ordJ N.nontrivJ
  have hKR : UniqueDiffOn ℝ N.K := Calc.uniqueDiffOn_of_ordConnected N.ordK N.nontrivK
  have hωL : ContDiffOn ℝ 3 ωL DL :=
    N.left.solution.2.2.1.log (fun p hp => (N.left.solution.2.2.2.2.2.1 p hp).ne')
  have hωR : ContDiffOn ℝ 3 ωR DR :=
    N.right.solution.2.2.1.log (fun p hp => (N.right.solution.2.2.2.2.2.1 p hp).ne')
  have matchTaylor {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f DL)
      (hg : ContDiffOn ℝ 3 g DR)
      (he : EqOn (fun v => f (N.b,v)) (Ode.taylorPoly 3
        (fun j => iteratedDerivWithin j (fun v => g (N.b,v)) N.K 0)) N.J) :
      ∀ j ≤ 3, (VL^[j] f) (N.b,N.x0) = (VR^[j] g) (N.b,N.x0) := by
    intro j hj
    rw [GGGou2.iterate_partialV_edge hJL N.left.solution.2.1 hb j
        (hf.of_le (by exact_mod_cast hj)) N.x0 N.memJ,
      GGGou2.iterate_partialV_edge hKR N.right.solution.2.1 hb j
        (hg.of_le (by exact_mod_cast hj)) N.x0 N.memK,
      iteratedDerivWithin_congr he N.memJ, hzero]
    exact auxiliaryVanishingJets_taylorInitial hJL (hzero ▸ N.memJ) 3 _ hj
  have eφ : ∀ j ≤ 3, (VL^[j] N.left.φ) (N.b,N.x0) =
      (VR^[j] N.right.φ) (N.b,N.x0) :=
    matchTaylor N.left.solution.2.2.2.2.1 N.right.solution.2.2.2.2.1 hTaylorφ
  have eω : ∀ j ≤ 3, (VL^[j] ωL) (N.b,N.x0) = (VR^[j] ωR) (N.b,N.x0) :=
    matchTaylor hωL hωR hTaylorω
  have ew1 := eω 1 (by norm_num)
  have ew2 := eω 2 (by norm_num)
  have ew3 := eω 3 (by norm_num)
  have ef1 := eφ 1 (by norm_num)
  have ef2 := eφ 2 (by norm_num)
  have ef3 := eφ 3 (by norm_num)
  dsimp only [VL,VR,DL,DR,ωL,ωR,Function.iterate_succ_apply,Function.iterate_zero,
    id_eq] at ew1 ew2 ew3 ef1 ef2 ef3
  rcases Ode4.bn08_lapse_jets N.left.solution.2.1 N.left.solution.2.2.1
    N.left.solution.2.2.2.2.2.1 hpL with ⟨zL1,zL2,zL3⟩
  rcases Ode4.bn08_lapse_jets N.right.solution.2.1 N.right.solution.2.2.1
    N.right.solution.2.2.2.2.2.1 hpR with ⟨zR1,zR2,zR3⟩
  have ez : ∀ j ≤ 3, (VL^[j] N.left.Ω2) (N.b,N.x0) =
      (VR^[j] N.right.Ω2) (N.b,N.x0) := by
    intro j hj
    interval_cases j
    · exact N.lapse N.b hb
    · change VL N.left.Ω2 _ = VR N.right.Ω2 _
      dsimp only [VL,VR,DL,DR]
      rw [zL1,zR1,N.lapse N.b hb, ew1]
    · change VL (VL N.left.Ω2) _ = VR (VR N.right.Ω2) _
      dsimp only [VL,VR,DL,DR]
      rw [zL2,zR2,N.lapse N.b hb, ew1, ew2]
    · change VL (VL (VL N.left.Ω2)) _ = VR (VR (VR N.right.Ω2)) _
      dsimp only [VL,VR,DL,DR]
      rw [zL3,zR3,N.lapse N.b hb, ew1, ew2, ew3]
  rcases Ode4.bn08_radius_recursion N.left.solution (by norm_num) hpL with ⟨rL2,rL3,rL4⟩
  rcases Ode4.bn08_radius_recursion N.right.solution (by norm_num) hpR with ⟨rR2,rR3,rR4⟩
  have er2 : VL (VL N.left.r) (N.b,N.x0) = VR (VR N.right.r) (N.b,N.x0) := by
    dsimp only [VL,VR,DL,DR]
    rw [rL2,rR2,ew1,ef1,hinitR,N.radius N.b hb]
  have er3 : VL (VL (VL N.left.r)) (N.b,N.x0) = VR (VR (VR N.right.r)) (N.b,N.x0) := by
    dsimp only [VL,VR,DL,DR] at er2 ⊢
    rw [rL3,rR3,ew1,ew2,
      ef1,ef2,hinitR,N.radius N.b hb,er2]
  have er4 : VL (VL (VL (VL N.left.r))) (N.b,N.x0) =
      VR (VR (VR (VR N.right.r))) (N.b,N.x0) := by
    dsimp only [VL,VR,DL,DR] at er2 er3 ⊢
    rw [rL4,rR4,ew1,ew2,ew3,
      ef1,ef2,ef3,
      hinitR,N.radius N.b hb,er2,er3]
  have hinit : N.InitialJets N.b := by
    refine ⟨ez,eφ,?_⟩
    intro j hj
    interval_cases j
    · exact N.radius N.b hb
    · exact hinitR
    · exact er2
    · exact er3
    · exact er4
  intro u hu
  have hnormal := Ode4.bn08_normalJets N hb hinit u hu
  have hsecond := Ode4.bn08_secondJets N hb hinit u hu
  have hthird := Ode4.bn08_thirdJets N hb hinit u hu
  refine ⟨hnormal.2.2, ?_, hnormal.1⟩
  intro j hj
  interval_cases j
  · exact congrArg Real.log (N.lapse u hu)
  · exact hsecond.2.2.1
  · exact hsecond.2.2.2.2
  · exact hthird.2

/-- Finite Leibniz convolution of V-jets, as obtained by differentiating the
three source wave equations in `main-2026-12-04.tex` L1981. -/
noncomputable def auxiliaryJetProduct (n : ℕ) (F G : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*F i*G (n-i)

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): regularity and identities of the three mixed PDE sources,
with exactly Ck scalar/lapse and C(k+1) radius regularity. -/
theorem auxiliarySources {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hrpos : ∀ p ∈ D, 0 < r p) :
    ContDiffOn ℝ (k - 1 : ℕ) (bn08PhiSource D r φ) D ∧
    ContDiffOn ℝ (k - 1 : ℕ) (bn08LogSource Λ D Ω2 φ) D ∧
    ContDiffOn ℝ k (bn08RadiusSource Λ Ω2 r) D ∧
    EqOn (partialU D (partialV D φ)) (bn08PhiSource D r φ) D ∧
    EqOn (partialU D (partialV D (fun p => Real.log (Ω2 p)))) (bn08LogSource Λ D Ω2 φ) D ∧
    EqOn (partialU D (partialV D r)) (bn08RadiusSource Λ Ω2 r) D := by
  obtain ⟨hk, hD, hΩ, hr, hφ, hΩpos, heqs⟩ := hsol
  have hφ' : ContDiffOn ℝ (k - 1 + 1 : ℕ) φ D := hφ.of_le (by norm_cast; omega)
  have hr' : ContDiffOn ℝ (k - 1 + 1 : ℕ) r D := hr.of_le (by norm_cast; omega)
  have hP := contDiffOn_partialU hD hφ'
  have hQ := contDiffOn_partialV hD hφ'
  have hA := contDiffOn_partialU hD hr'
  have hB := contDiffOn_partialV hD hr'
  have hΩ' : ContDiffOn ℝ (k - 1 : ℕ) Ω2 D := hΩ.of_le (by norm_cast; omega)
  have hr₀ : ContDiffOn ℝ (k - 1 : ℕ) r D := hr.of_le (by norm_cast; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hA.mul hQ).add (hB.mul hP)).neg.div (contDiffOn_const.mul hr₀)
      (fun p hp => mul_ne_zero (by norm_num) (hrpos p hp).ne')
  · exact (hP.neg.mul hQ).add ((contDiffOn_const.mul hΩ').div_const 2)
  · exact ((contDiffOn_const.mul hΩ).mul (hr.of_le (by norm_cast; omega))).div_const 2
  · intro p hp
    have hw := (heqs p hp).1
    dsimp [bn08PhiSource]
    apply (eq_div_iff (mul_ne_zero (by norm_num) (hrpos p hp).ne')).mpr
    linear_combination hw
  · intro p hp
    have hw := (heqs p hp).2.2.1
    dsimp [bn08LogSource]
    linarith
  · intro p hp
    have hw := (heqs p hp).2.1
    dsimp [bn08RadiusSource]
    linarith


/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): all-order Leibniz rule for the actual V-jets on a closed rectangle. -/
theorem auxiliaryNormal_product {I J : Set ℝ} {n : ℕ} {f g : ℝ × ℝ → ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hf : ContDiffOn ℝ n f (I ×ˢ J)) (hg : ContDiffOn ℝ n g (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    ((partialV (I ×ˢ J))^[n] (fun q => f q*g q)) p =
      auxiliaryJetProduct n (fun i => ((partialV (I ×ˢ J))^[i] f) p)
        (fun i => ((partialV (I ×ˢ J))^[i] g) p) := by
  have hJU : UniqueDiffOn ℝ J := Calc.uniqueDiffOn_of_ordConnected hJ hJn
  have hfs : ContDiffOn ℝ n (fun v => f (p.1,v)) J :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨hp.1,hv⟩)
  have hgs : ContDiffOn ℝ n (fun v => g (p.1,v)) J :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨hp.1,hv⟩)
  rw [GGGou2.iterate_partialV_edge hJU hD hp.1 n (hf.mul hg) p.2 hp.2]
  change iteratedDerivWithin n ((fun v => f (p.1,v)) * (fun v => g (p.1,v))) J p.2 = _
  rw [iteratedDerivWithin_mul hp.2 hJU (hfs p.2 hp.2) (hgs p.2 hp.2)]
  unfold auxiliaryJetProduct
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
  dsimp only
  rw [GGGou2.iterate_partialV_edge hJU hD hp.1 i (hf.of_le (by exact_mod_cast hin)) p.2 hp.2,
    GGGou2.iterate_partialV_edge hJU hD hp.1 (n-i)
      (hg.of_le (by exact_mod_cast (Nat.sub_le n i))) p.2 hp.2]

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): linearity of the differentiated V-jet equations. -/
theorem auxiliaryNormal_add {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (n : ℕ) :
    ∀ {f g : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
      ∀ p ∈ D, ((partialV D)^[n] (fun q => f q + g q)) p =
        ((partialV D)^[n] f) p + ((partialV D)^[n] g) p := by
  induction n with
  | zero => intro f g _ _ p _; rfl
  | succ n ih =>
    intro f g hf hg p hp
    have he : EqOn (partialV D (fun q => f q + g q))
        (fun q => partialV D f q + partialV D g q) D := fun q hq =>
      DoubleNull.partialV_add (hD q hq)
        (hf.differentiableOn (by simp) q hq)
        (hg.differentiableOn (by simp) q hq)
    rw [Function.iterate_succ_apply, Calc.iterate_partialV_congr n he hp,
      ih (contDiffOn_partialV hD hf) (contDiffOn_partialV hD hg) p hp,
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): linearity of the differentiated V-jet equations. -/
theorem auxiliaryNormal_const_mul {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (n : ℕ)
    (c : ℝ) : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f D → ∀ p ∈ D,
      ((partialV D)^[n] (fun q => c * f q)) p = c * ((partialV D)^[n] f) p := by
  induction n with
  | zero => intro f _ p _; rfl
  | succ n ih =>
    intro f hf p hp
    have he : EqOn (partialV D (fun q => c * f q))
        (fun q => c * partialV D f q) D := by
      intro q hq
      exact jetPartial_const_mul (hD q hq)
        (hf.differentiableOn (by simp) q hq) (0,1) c
    rw [Function.iterate_succ_apply, Calc.iterate_partialV_congr n he hp,
      ih (contDiffOn_partialV hD hf) p hp, ← Function.iterate_succ_apply]

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): the actual all-order differentiated PDE hierarchy along V=0. -/
theorem auxiliaryNormal_scalar_hierarchy {I J : Set ℝ} {k n : ℕ} {Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) (hn : n + 1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let U := partialU (I ×ˢ J)
    let V := partialV (I ×ˢ J)
    let jet := fun f i => (V^[i] f) p
    2 * auxiliaryJetProduct n (jet r) (jet (bn08PhiSource (I ×ˢ J) r φ)) =
      -auxiliaryJetProduct n (jet (U r)) (jet (V φ)) -
        auxiliaryJetProduct n (jet (V r)) (jet (U φ)) := by
  let D := I ×ˢ J
  have hD := hsol.2.1
  have hr : ContDiffOn ℝ (n + 1 : ℕ) r D := hsol.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have hφ : ContDiffOn ℝ (n + 1 : ℕ) φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hA := contDiffOn_partialU hD hr
  have hB := contDiffOn_partialV hD hr
  have hP := contDiffOn_partialU hD hφ
  have hQ := contDiffOn_partialV hD hφ
  have hrn : ContDiffOn ℝ n r D := hr.of_le (by norm_cast; omega)
  obtain ⟨hF, _, _, heF, _, _⟩ := auxiliarySources hsol hrpos
  have hFn : ContDiffOn ℝ n (bn08PhiSource D r φ) D :=
    hF.of_le (by exact_mod_cast (show n ≤ k-1 by omega))
  have he : EqOn (fun q => 2 * (r q * bn08PhiSource D r φ q))
      (fun q => -1 * (partialU D r q * partialV D φ q) +
        -1 * (partialV D r q * partialU D φ q)) D := by
    intro q hq
    have hw := (hsol.2.2.2.2.2.2 q hq).1
    rw [heF hq] at hw
    linarith
  have he' := Calc.iterate_partialV_congr n he hp
  rw [auxiliaryNormal_const_mul hD n 2 (hrn.mul hFn) p hp,
    auxiliaryNormal_add hD n (contDiffOn_const.mul (hA.mul hQ))
      (contDiffOn_const.mul (hB.mul hP)) p hp,
    auxiliaryNormal_const_mul hD n (-1) (hA.mul hQ) p hp,
    auxiliaryNormal_const_mul hD n (-1) (hB.mul hP) p hp,
    auxiliaryNormal_product hJ hJn hD hrn hFn hp,
    auxiliaryNormal_product hJ hJn hD hA hQ hp,
    auxiliaryNormal_product hJ hJn hD hB hP hp] at he'
  dsimp only
  change 2 * auxiliaryJetProduct n _ _ = -auxiliaryJetProduct n _ _ - auxiliaryJetProduct n _ _
  dsimp only [D] at he'
  linarith

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): the actual all-order differentiated PDE hierarchy along V=0. -/
theorem auxiliaryNormal_log_hierarchy {I J : Set ℝ} {k n : ℕ} {Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ) (hn : n + 1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let U := partialU (I ×ˢ J)
    let V := partialV (I ×ˢ J)
    let jet := fun f i => (V^[i] f) p
    (V^[n] (bn08LogSource Λ (I ×ˢ J) Ω2 φ)) p =
      -auxiliaryJetProduct n (jet (U φ)) (jet (V φ)) +
        (Λ/2) * jet Ω2 n := by
  let D := I ×ˢ J
  have hD := hsol.2.1
  have hφ : ContDiffOn ℝ (n+1 : ℕ) φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hΩ : ContDiffOn ℝ n Ω2 D := hsol.2.2.1.of_le
    (by exact_mod_cast (show n ≤ k by omega))
  have hP := contDiffOn_partialU hD hφ
  have hQ := contDiffOn_partialV hD hφ
  have he : EqOn (bn08LogSource Λ D Ω2 φ)
      (fun q => -1 * (partialU D φ q * partialV D φ q) + (Λ/2)*Ω2 q) D := by
    intro q _
    dsimp only [bn08LogSource]
    ring
  have he' := Calc.iterate_partialV_congr n he hp
  rw [auxiliaryNormal_add hD n (contDiffOn_const.mul (hP.mul hQ))
      (contDiffOn_const.mul hΩ) p hp,
    auxiliaryNormal_const_mul hD n (-1) (hP.mul hQ) p hp,
    auxiliaryNormal_const_mul hD n (Λ/2) hΩ p hp,
    auxiliaryNormal_product hJ hJn hD hP hQ hp] at he'
  dsimp only [D] at he'
  dsimp only
  linarith

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): the actual one-sided tangential derivatives of all transverse
jets, including the highest order. This is the Schwarz–Peano step for general k. -/
theorem auxiliaryVanishingJets_transverseDerivatives {I J : Set ℝ} {k : ℕ} {Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (_hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) :
    (∀ n : ℕ, n+1 ≤ k → ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[n+1] φ) (u,p.2))
        (((partialV (I ×ˢ J))^[n] (bn08PhiSource (I ×ˢ J) r φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[n+1]
        (fun q => Real.log (Ω2 q))) (u,p.2))
        (((partialV (I ×ˢ J))^[n] (bn08LogSource Λ (I ×ˢ J) Ω2 φ)) p) I p.1) ∧
    (∀ n : ℕ, n+1 ≤ k+1 → ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[n+1] r) (u,p.2))
        (((partialV (I ×ˢ J))^[n] (bn08RadiusSource Λ Ω2 r)) p) I p.1) := by
  obtain ⟨hF,hG,hH,heφ,heω,her⟩ := auxiliarySources hsol hrpos
  have hD := hsol.2.1
  have hω : ContDiffOn ℝ k (fun q => Real.log (Ω2 q)) (I ×ˢ J) :=
    hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have base {f H : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (I ×ˢ J))
      (he : EqOn (partialU (I ×ˢ J) (partialV (I ×ˢ J) f)) H (I ×ˢ J)) :
      ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun u => partialV (I ×ˢ J) f (u,p.2)) (H p) I p.1 := by
    intro p hp
    have h := Calc.hasDerivWithinAt_slice_partialU hp.2
      ((contDiffOn_partialV hD hf).differentiableOn one_ne_zero p hp)
    rw [he hp] at h
    exact h
  constructor
  · intro n hn p hp
    exact ⟨GGGou2.pureV_mixed_derivative hI hJ hJn hD n
      (hsol.2.2.2.2.1.of_le (by exact_mod_cast hn))
      (hF.of_le (by exact_mod_cast (show n ≤ k-1 by omega)))
      (base (hsol.2.2.2.2.1.of_le (by exact_mod_cast hsol.1)) heφ) p hp,
      GGGou2.pureV_mixed_derivative hI hJ hJn hD n
      (hω.of_le (by exact_mod_cast hn))
      (hG.of_le (by exact_mod_cast (show n ≤ k-1 by omega)))
      (base (hω.of_le (by exact_mod_cast hsol.1)) heω) p hp⟩
  · intro n hn p hp
    exact GGGou2.pureV_mixed_derivative hI hJ hJn hD n
      (hsol.2.2.2.1.of_le (by exact_mod_cast hn))
      (hH.of_le (by exact_mod_cast (show n ≤ k by omega)))
      (base (hsol.2.2.2.1.of_le (by exact_mod_cast (show 2 ≤ k+1 by have := hsol.1; omega))) her) p hp

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): scalar version of the finite-vector uniqueness theorem,
used at each order of the triangular jet induction. -/
theorem auxiliaryScalar_unique {a b : ℝ} {α β f g : ℝ → ℝ}
    (hab : a ≤ b) (hα : ContinuousOn α (Icc a b))
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (α u*f u+β u) (Icc a b) u)
    (hg : ∀ u ∈ Icc a b, HasDerivWithinAt g (α u*g u+β u) (Icc a b) u)
    (hinit : f b = g b) : EqOn f g (Icc a b) := by
  let A := fun u => α u • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
  let B := fun u (_ : Fin 1) => β u
  let F := fun u (_ : Fin 1) => f u
  let G := fun u (_ : Fin 1) => g u
  have hA : ContinuousOn A (Icc a b) := hα.smul continuousOn_const
  have hF : ∀ u ∈ Icc a b, HasDerivWithinAt F (A u (F u)+B u) (Icc a b) u := by
    intro u hu
    exact hasDerivWithinAt_pi.mpr (fun i => by simpa [A,B,F] using hf u hu)
  have hG : ∀ u ∈ Icc a b, HasDerivWithinAt G (A u (G u)+B u) (Icc a b) u := by
    intro u hu
    exact hasDerivWithinAt_pi.mpr (fun i => by simpa [A,B,G] using hg u hu)
  have h := Bnc04.auxiliaryVanishingJets_transportAgreement hab hA hF hG
    (by funext i; exact hinit)
  intro u hu
  exact congrFun (h hu) 0

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2015, L1981): equality of log-lapse jets determines lapse jets at every
order, using the first-order identity Omega2'=Omega2*(log Omega2)'. -/
theorem auxiliaryJets_lapseInitial {s t : Set ℝ} {x : ℝ} {n : ℕ} {f g : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hxs : x ∈ s) (hxt : x ∈ t)
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g t)
    (hfp : ∀ y ∈ s, 0 < f y) (hgp : ∀ y ∈ t, 0 < g y)
    (h0 : f x = g x)
    (he : JetsAgree s t x n (fun y => Real.log (f y)) (fun y => Real.log (g y))) :
    JetsAgree s t x n f g := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases j with _ | m
    · exact h0
    have hmn : (m+1 : ℕ) ≤ n := hj
    have hmn' : (m : WithTop ℕ∞)+1 ≤ n := by exact_mod_cast hmn
    have hF : ContDiffOn ℝ m f s := hf.of_le (by exact_mod_cast (show m ≤ n by omega))
    have hG : ContDiffOn ℝ m g t := hg.of_le (by exact_mod_cast (show m ≤ n by omega))
    have hLF := hf.log (fun y hy => (hfp y hy).ne')
    have hLG := hg.log (fun y hy => (hgp y hy).ne')
    have hLFd := hLF.derivWithin hs hmn'
    have hLGd := hLG.derivWithin ht hmn'
    have eqF : EqOn (derivWithin f s) (f * derivWithin (fun y => Real.log (f y)) s) s := by
      intro y hy
      rw [Pi.mul_apply,derivWithin.log (hf.differentiableOn (by exact_mod_cast (show n ≠ 0 by omega)) y hy)
        (hfp y hy).ne' (hs y hy)]
      field_simp [(hfp y hy).ne']
    have eqG : EqOn (derivWithin g t) (g * derivWithin (fun y => Real.log (g y)) t) t := by
      intro y hy
      rw [Pi.mul_apply,derivWithin.log (hg.differentiableOn (by exact_mod_cast (show n ≠ 0 by omega)) y hy)
        (hgp y hy).ne' (ht y hy)]
      field_simp [(hgp y hy).ne']
    have ep := auxiliaryJets_mul hs ht hxs hxt hF hLFd hG hLGd
      (fun i hi => ih i (by omega) (by omega))
      (auxiliaryJets_deriv (fun i hi => he i (hi.trans hmn)))
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_succ',
      iteratedDerivWithin_congr eqF hxs,iteratedDerivWithin_congr eqG hxt]
    exact ep m le_rfl

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2017–2023, L1981): the within-domain transverse radius ODE follows
from the frozen Raychaudhuri equation for every k>=2. -/
theorem auxiliaryRadius_constraint
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) :
    EqOn (partialV D (partialV D r))
      (fun p => partialV D (fun q => Real.log (Ω2 q)) p * partialV D r p -
        r p * (partialV D φ p) ^ 2) D := by
  obtain ⟨hk, hD, hΩc, hrc, _, hpos, heqs⟩ := hsol
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hΩc.of_le (by exact_mod_cast (show 1 ≤ k by omega))
  have hr2 : ContDiffOn ℝ 2 r D := hrc.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  intro p hp
  have hne := (hpos p hp).ne'
  have dΩ := hΩ1.differentiableOn (by norm_num) p hp
  have hinv := (hasFDerivAt_inv hne).comp_hasFDerivWithinAt p dΩ.hasFDerivWithinAt
  simp only [Function.comp_def] at hinv
  have hInv : partialV D (fun q => (Ω2 q)⁻¹) p =
      -((Ω2 p)⁻¹ ^ 2) * partialV D Ω2 p := by
    rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hinv (hD p hp)]
    simp [partialV, ContinuousLinearMap.comp_apply, inv_pow]
    ring
  have hlog := GT03.partialV_log (hD p hp) dΩ hne
  have hRay := (heqs p hp).2.2.2.2
  rw [DoubleNull.partialV_mul (hD p hp) hinv.differentiableWithinAt
    (DoubleNull.differentiableWithinAt_partialV hr2 hD hp), hInv] at hRay
  have hmul : (Ω2 p)⁻¹ * (partialV D (partialV D r) p -
      partialV D (fun q => Real.log (Ω2 q)) p * partialV D r p +
      r p * (partialV D φ p) ^ 2) = 0 := by
    rw [hlog]
    linear_combination hRay
  have hz := (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hne)
  linarith

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2017–2023, L1981): restriction of the frozen radius constraint to
an outgoing one-dimensional characteristic, with within-interval derivatives. -/
theorem auxiliaryRadius_slice_ode {I J : Set ℝ} {k : ℕ} {Λ u : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hJ : UniqueDiffOn ℝ J) (hu : u ∈ I) :
    EqOn (derivWithin (derivWithin (fun v => r (u,v)) J) J)
      (fun v => derivWithin (fun v => Real.log (Ω2 (u,v))) J v *
        derivWithin (fun v => r (u,v)) J v - r (u,v)*
        (derivWithin (fun v => φ (u,v)) J v)^2) J := by
  let D := I ×ˢ J
  have hD := hsol.2.1
  have hk := hsol.1
  have hrc : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_cast; omega)
  have hφc : ContDiffOn ℝ 1 φ D := hsol.2.2.2.2.1.of_le (by norm_cast; omega)
  have hωc : ContDiffOn ℝ 1 (fun p => Real.log (Ω2 p)) D :=
    (hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).of_le (by norm_cast; omega)
  intro v hv
  have e2 := GGGou2.iterate_partialV_edge hJ hD hu 2 hrc v hv
  have er := GGGou2.iterate_partialV_edge hJ hD hu 1 (hrc.of_le (by norm_num)) v hv
  have eφ := GGGou2.iterate_partialV_edge hJ hD hu 1 hφc v hv
  have eω := GGGou2.iterate_partialV_edge hJ hD hu 1 hωc v hv
  have hc := auxiliaryRadius_constraint hsol (show (u,v) ∈ D from ⟨hu,hv⟩)
  simp only [Function.iterate_succ_apply,Function.iterate_zero,id_eq,
    iteratedDerivWithin_succ',iteratedDerivWithin_zero] at e2 er eφ eω
  rw [← e2,hc]
  dsimp only
  rw [er,eφ,eω]

/-- A side of the auxiliary/background characteristic interface, paper
L1947–1966 and L1981. Only the frozen Ck solution and positive-radius domain
used by the transport proof are recorded. -/
structure AuxiliaryJetSide (k : ℕ) (Λ : ℝ) (I J : Set ℝ) where
  Ω2 : ℝ × ℝ → ℝ
  r : ℝ × ℝ → ℝ
  φ : ℝ × ℝ → ℝ
  solution : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ
  radius_pos : ∀ p ∈ I ×ˢ J, 0 < r p

/-- Minimal unfrozen carrier for the two source solutions along V=0,
arXiv v1 L.2006–2025 and L1981. Instantiate a=u_in, b=-epsilon, x0=0.
The transverse intervals may lie on opposite sides of zero. -/
structure AuxiliaryJetInterface (k : ℕ) (Λ : ℝ) where
  a : ℝ
  b : ℝ
  x0 : ℝ
  J : Set ℝ
  K : Set ℝ
  ab : a < b
  ordJ : J.OrdConnected
  ordK : K.OrdConnected
  nontrivJ : J.Nontrivial
  nontrivK : K.Nontrivial
  memJ : x0 ∈ J
  memK : x0 ∈ K
  left : AuxiliaryJetSide k Λ (Icc a b) J
  right : AuxiliaryJetSide k Λ (Icc a b) K
  lapse : ∀ u ∈ Icc a b, left.Ω2 (u,x0) = right.Ω2 (u,x0)
  radius : ∀ u ∈ Icc a b, left.r (u,x0) = right.r (u,x0)
  scalar : ∀ u ∈ Icc a b, left.φ (u,x0) = right.φ (u,x0)

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): conversion between frozen normal jets and one-sided slice jets. -/
theorem auxiliaryNormal_jets_iff {I J K : Set ℝ} {u x : ℝ} {n : ℕ}
    {f g : ℝ × ℝ → ℝ} (hJ : UniqueDiffOn ℝ J) (hK : UniqueDiffOn ℝ K)
    (hDL : UniqueDiffOn ℝ (I ×ˢ J)) (hDR : UniqueDiffOn ℝ (I ×ˢ K))
    (hu : u ∈ I) (hxJ : x ∈ J) (hxK : x ∈ K)
    (hf : ContDiffOn ℝ n f (I ×ˢ J)) (hg : ContDiffOn ℝ n g (I ×ˢ K)) :
    (∀ j ≤ n, ((partialV (I ×ˢ J))^[j] f) (u,x) = ((partialV (I ×ˢ K))^[j] g) (u,x)) ↔
      JetsAgree J K x n (fun v => f (u,v)) (fun v => g (u,v)) := by
  constructor <;> intro he j hj
  · rw [← GGGou2.iterate_partialV_edge hJ hDL hu j (hf.of_le (by exact_mod_cast hj)) x hxJ,
      ← GGGou2.iterate_partialV_edge hK hDR hu j (hg.of_le (by exact_mod_cast hj)) x hxK]
    exact he j hj
  · rw [GGGou2.iterate_partialV_edge hJ hDL hu j (hf.of_le (by exact_mod_cast hj)) x hxJ,
      GGGou2.iterate_partialV_edge hK hDR hu j (hg.of_le (by exact_mod_cast hj)) x hxK]
    exact he j hj

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): at each jet order the radius constraint supplies one more
radius jet from the lower scalar/log-lapse jets and the first radius jet. -/
theorem AuxiliaryJetInterface.radius_from_lower {k n : ℕ} {Λ u : ℝ}
    (N : AuxiliaryJetInterface k Λ) (hn : n ≤ k) (hu : u ∈ Icc N.a N.b)
    (heφ : ∀ j ≤ n, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (u,N.x0))
    (heω : ∀ j ≤ n, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
      (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (u,N.x0))
    (heR : partialV (Icc N.a N.b ×ˢ N.J) N.left.r (u,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (u,N.x0)) :
    ∀ j ≤ n+1, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.r) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.r) (u,N.x0) := by
  have hJ := Calc.uniqueDiffOn_of_ordConnected N.ordJ N.nontrivJ
  have hK := Calc.uniqueDiffOn_of_ordConnected N.ordK N.nontrivK
  have hDL := N.left.solution.2.1
  have hDR := N.right.solution.2.1
  have hrL : ContDiffOn ℝ (n+1 : ℕ) N.left.r (Icc N.a N.b ×ˢ N.J) :=
    N.left.solution.2.2.2.1.of_le (by norm_cast; omega)
  have hrR : ContDiffOn ℝ (n+1 : ℕ) N.right.r (Icc N.a N.b ×ˢ N.K) :=
    N.right.solution.2.2.2.1.of_le (by norm_cast; omega)
  have hφL : ContDiffOn ℝ n N.left.φ (Icc N.a N.b ×ˢ N.J) :=
    N.left.solution.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hφR : ContDiffOn ℝ n N.right.φ (Icc N.a N.b ×ˢ N.K) :=
    N.right.solution.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hωL : ContDiffOn ℝ n (fun p => Real.log (N.left.Ω2 p)) (Icc N.a N.b ×ˢ N.J) :=
    (N.left.solution.2.2.1.log (fun p hp => (N.left.solution.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hn)
  have hωR : ContDiffOn ℝ n (fun p => Real.log (N.right.Ω2 p)) (Icc N.a N.b ×ˢ N.K) :=
    (N.right.solution.2.2.1.log (fun p hp => (N.right.solution.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hn)
  have slice {f : ℝ × ℝ → ℝ} {S : Set ℝ} {m : ℕ}
      (hf : ContDiffOn ℝ m f (Icc N.a N.b ×ˢ S)) : ContDiffOn ℝ m (fun v => f (u,v)) S :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨hu,hv⟩)
  have hR1 : derivWithin (fun v => N.left.r (u,v)) N.J N.x0 =
      derivWithin (fun v => N.right.r (u,v)) N.K N.x0 := by
    have hL := Calc.hasDerivWithinAt_slice_partialV hu
      (N.left.solution.2.2.2.1.differentiableOn (by simp) (u,N.x0) ⟨hu,N.memJ⟩)
    have hR := Calc.hasDerivWithinAt_slice_partialV hu
      (N.right.solution.2.2.2.1.differentiableOn (by simp) (u,N.x0) ⟨hu,N.memK⟩)
    rw [hL.derivWithin (hJ _ N.memJ),hR.derivWithin (hK _ N.memK)]
    exact heR
  apply (auxiliaryNormal_jets_iff hJ hK hDL hDR hu N.memJ N.memK hrL hrR).mpr
  exact auxiliaryVanishingJets_radiusInitial hJ hK N.memJ N.memK (slice hrL) (slice hrR)
    (slice hωL) (slice hωR) (slice hφL) (slice hφR)
    ((auxiliaryNormal_jets_iff hJ hK hDL hDR hu N.memJ N.memK hωL hωR).mp heω)
    ((auxiliaryNormal_jets_iff hJ hK hDL hDR hu N.memJ N.memK hφL hφR).mp heφ)
    (N.radius u hu) hR1 (auxiliaryRadius_slice_ode N.left.solution hJ hu)
    (auxiliaryRadius_slice_ode N.right.solution hK hu)

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): algebraic isolation of the top differentiated product. -/
theorem auxiliaryJetProduct_congr {n : ℕ} {F G F' G' : ℕ → ℝ}
    (hF : ∀ i ≤ n, F i = F' i) (hG : ∀ i ≤ n, G i = G' i) :
    auxiliaryJetProduct n F G = auxiliaryJetProduct n F' G' := by
  unfold auxiliaryJetProduct
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  rw [hF i hin, hG (n-i) (Nat.sub_le n i)]

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): algebraic isolation of the top differentiated product. -/
theorem auxiliaryJetProduct_top_difference {n : ℕ} {F G F' G' : ℕ → ℝ}
    (hF : ∀ i ≤ n, F i = F' i) (hG : ∀ i < n, G i = G' i) :
    auxiliaryJetProduct n F G - auxiliaryJetProduct n F' G' = F 0 * (G n - G' n) := by
  unfold auxiliaryJetProduct
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have he : (∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * F (i+1) * G (n-(i+1))) =
      ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * F' (i+1) * G' (n-(i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [hF (i+1) (by omega), hG (n-(i+1)) (by omega)]
  rw [he, ← hF 0 (Nat.zero_le n)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  ring


/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): lower log-lapse agreement gives lapse agreement at every order. -/
theorem AuxiliaryJetInterface.lapse_from_log {k n : ℕ} {Λ u : ℝ}
    (N : AuxiliaryJetInterface k Λ) (hn : n ≤ k) (hu : u ∈ Icc N.a N.b)
    (heω : ∀ j ≤ n, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
      (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (u,N.x0)) :
    ∀ j ≤ n, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.Ω2) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.Ω2) (u,N.x0) := by
  have hJ := Calc.uniqueDiffOn_of_ordConnected N.ordJ N.nontrivJ
  have hK := Calc.uniqueDiffOn_of_ordConnected N.ordK N.nontrivK
  have hDL := N.left.solution.2.1
  have hDR := N.right.solution.2.1
  have hΩL : ContDiffOn ℝ n N.left.Ω2 (Icc N.a N.b ×ˢ N.J) :=
    N.left.solution.2.2.1.of_le (by exact_mod_cast hn)
  have hΩR : ContDiffOn ℝ n N.right.Ω2 (Icc N.a N.b ×ˢ N.K) :=
    N.right.solution.2.2.1.of_le (by exact_mod_cast hn)
  have hωL := hΩL.log (fun p hp => (N.left.solution.2.2.2.2.2.1 p hp).ne')
  have hωR := hΩR.log (fun p hp => (N.right.solution.2.2.2.2.2.1 p hp).ne')
  have slice {f : ℝ × ℝ → ℝ} {S : Set ℝ}
      (hf : ContDiffOn ℝ n f (Icc N.a N.b ×ˢ S)) : ContDiffOn ℝ n (fun v => f (u,v)) S :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨hu,hv⟩)
  apply (auxiliaryNormal_jets_iff hJ hK hDL hDR hu N.memJ N.memK hΩL hΩR).mpr
  exact auxiliaryJets_lapseInitial hJ hK N.memJ N.memK (slice hΩL) (slice hΩR)
    (fun v hv => N.left.solution.2.2.2.2.2.1 (u,v) ⟨hu,hv⟩)
    (fun v hv => N.right.solution.2.2.2.2.2.1 (u,v) ⟨hu,hv⟩) (N.lapse u hu)
    ((auxiliaryNormal_jets_iff hJ hK hDL hDR hu N.memJ N.memK hωL hωR).mp heω)

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): equal normal traces have equal tangential normal derivatives,
through every order for which the differentiated fields are C1. -/
theorem AuxiliaryJetInterface.tangential_from_normal {k n : ℕ} {Λ : ℝ}
    (N : AuxiliaryJetInterface k Λ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n+1 : ℕ) f (Icc N.a N.b ×ˢ N.J))
    (hg : ContDiffOn ℝ (n+1 : ℕ) g (Icc N.a N.b ×ˢ N.K))
    (he : ∀ j ≤ n, ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[j] f) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] g) (u,N.x0)) :
    ∀ j ≤ n, ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[j] (partialU (Icc N.a N.b ×ˢ N.J) f)) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (partialU (Icc N.a N.b ×ˢ N.K) g)) (u,N.x0) := by
  have hIn : (Icc N.a N.b).Nontrivial :=
    ⟨N.a,⟨le_rfl,N.ab.le⟩,N.b,⟨N.ab.le,le_rfl⟩,N.ab.ne⟩
  have hDL := (bn08_rectangle_calculus ordConnected_Icc N.ordJ hIn N.nontrivJ).1
  have hDR := (bn08_rectangle_calculus ordConnected_Icc N.ordK hIn N.nontrivK).1
  have hclL := (bn08_rectangle_calculus ordConnected_Icc N.ordJ hIn N.nontrivJ).2
  have hclR := (bn08_rectangle_calculus ordConnected_Icc N.ordK hIn N.nontrivK).2
  intro j hj u hu
  have hf' : ContDiffOn ℝ (j+1 : ℕ) f (Icc N.a N.b ×ˢ N.J) := hf.of_le (by norm_cast; omega)
  have hg' : ContDiffOn ℝ (j+1 : ℕ) g (Icc N.a N.b ×ˢ N.K) := hg.of_le (by norm_cast; omega)
  rw [Calc.iterate_partialV_partialU_comm hDL hclL j hf' ⟨hu,N.memJ⟩,
    Calc.iterate_partialV_partialU_comm hDR hclR j hg' ⟨hu,N.memK⟩]
  exact Calc.partialU_edge_eq ordConnected_Icc hIn hu N.memJ N.memK
    ((Calc.contDiffOn_iterate_partialV hDL j 1 (by simpa [Nat.add_comm] using hf')).differentiableOn
      one_ne_zero (u,N.x0) ⟨hu,N.memJ⟩)
    ((Calc.contDiffOn_iterate_partialV hDR j 1 (by simpa [Nat.add_comm] using hg')).differentiableOn
      one_ne_zero (u,N.x0) ⟨hu,N.memK⟩) (he j hj)

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): the common radius/lapse trace and one initial radius derivative
propagate the first transverse radius jet, by the radius wave equation. -/
theorem AuxiliaryJetInterface.firstRadius {k : ℕ} {Λ : ℝ}
    (N : AuxiliaryJetInterface k Λ)
    (hinit : partialV (Icc N.a N.b ×ˢ N.J) N.left.r (N.b,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (N.b,N.x0)) :
    ∀ u ∈ Icc N.a N.b, partialV (Icc N.a N.b ×ˢ N.J) N.left.r (u,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (u,N.x0) := by
  have hIn : (Icc N.a N.b).Nontrivial :=
    ⟨N.a,⟨le_rfl,N.ab.le⟩,N.b,⟨N.ab.le,le_rfl⟩,N.ab.ne⟩
  have hL := auxiliaryVanishingJets_transverseDerivatives ordConnected_Icc N.ordJ hIn N.nontrivJ
    N.left.solution N.left.radius_pos
  have hR := auxiliaryVanishingJets_transverseDerivatives ordConnected_Icc N.ordK hIn N.nontrivK
    N.right.solution N.right.radius_pos
  apply auxiliaryScalar_unique N.ab.le (α := fun _ => 0)
    (β := fun u => Λ*N.left.Ω2 (u,N.x0)*N.left.r (u,N.x0)/2) continuousOn_const
    _ _ hinit
  · intro u hu
    simpa [bn08RadiusSource] using hL.2 0 (by have := N.left.solution.1; omega) (u,N.x0) ⟨hu,N.memJ⟩
  · intro u hu
    simpa [bn08RadiusSource,← N.lapse u hu,← N.radius u hu] using
      hR.2 0 (by have := N.right.solution.1; omega) (u,N.x0) ⟨hu,N.memK⟩

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): uniqueness in the multiplied highest-scalar-jet equation.
This is applied after the lower-jet source differences have been proved zero. -/
theorem auxiliaryScalar_multiplier_unique {a b : ℝ} {r A f g df dg : ℝ → ℝ}
    (hab : a ≤ b) (hr : ContinuousOn r (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hrpos : ∀ u ∈ Icc a b, 0 < r u)
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (df u) (Icc a b) u)
    (hg : ∀ u ∈ Icc a b, HasDerivWithinAt g (dg u) (Icc a b) u)
    (he : ∀ u ∈ Icc a b, 2*r u*(df u-dg u) = -A u*(f u-g u))
    (hinit : f b = g b) : EqOn f g (Icc a b) := by
  let α := fun u => -A u/(2*r u)
  let β := fun u => df u-α u*f u
  have hne : ∀ u ∈ Icc a b, 2*r u ≠ 0 :=
    fun u hu => mul_ne_zero (by norm_num) (hrpos u hu).ne'
  have hα : ContinuousOn α (Icc a b) :=
    hA.neg.div (continuousOn_const.mul hr) hne
  apply auxiliaryScalar_unique (β := β) hab hα _ _ hinit
  · intro u hu
    simpa [β] using hf u hu
  · intro u hu
    convert hg u hu using 1
    change -A u/(2*r u)*g u + (df u-(-A u/(2*r u))*f u) = dg u
    field_simp [(hrpos u hu).ne']
    linear_combination he u hu

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): induction step for the scalar jet. The differentiated PDE
and lower-jet agreement imply a common linear equation for the highest jet. -/
theorem AuxiliaryJetInterface.scalar_step {k n : ℕ} {Λ : ℝ}
    (N : AuxiliaryJetInterface k Λ) (hn : n+1 ≤ k)
    (heφ : ∀ j ≤ n, ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (u,N.x0))
    (heω : ∀ j ≤ n, ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[j] (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (u,N.x0))
    (heR : ∀ u ∈ Icc N.a N.b, partialV (Icc N.a N.b ×ˢ N.J) N.left.r (u,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (u,N.x0))
    (hinit : ((partialV (Icc N.a N.b ×ˢ N.J))^[n+1] N.left.φ) (N.b,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[n+1] N.right.φ) (N.b,N.x0)) :
    ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[n+1] N.left.φ) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[n+1] N.right.φ) (u,N.x0) := by
  let DL := Icc N.a N.b ×ˢ N.J
  let DR := Icc N.a N.b ×ˢ N.K
  let VL := partialV DL
  let VR := partialV DR
  let FL := bn08PhiSource DL N.left.r N.left.φ
  let FR := bn08PhiSource DR N.right.r N.right.φ
  have hIn : (Icc N.a N.b).Nontrivial :=
    ⟨N.a,⟨le_rfl,N.ab.le⟩,N.b,⟨N.ab.le,le_rfl⟩,N.ab.ne⟩
  have hIU := Calc.uniqueDiffOn_of_ordConnected ordConnected_Icc hIn
  have hL := auxiliaryVanishingJets_transverseDerivatives ordConnected_Icc N.ordJ hIn N.nontrivJ
    N.left.solution N.left.radius_pos
  have hR := auxiliaryVanishingJets_transverseDerivatives ordConnected_Icc N.ordK hIn N.nontrivK
    N.right.solution N.right.radius_pos
  have hRad : ∀ u ∈ Icc N.a N.b, ∀ j ≤ n+1,
      (VL^[j] N.left.r) (u,N.x0) = (VR^[j] N.right.r) (u,N.x0) :=
    fun u hu => N.radius_from_lower (by omega) hu (fun j hj => heφ j hj u hu)
      (fun j hj => heω j hj u hu) (heR u hu)
  have hA := N.tangential_from_normal
    (N.left.solution.2.2.2.1.of_le (by exact_mod_cast (show n+1 ≤ k+1 by omega)))
    (N.right.solution.2.2.2.1.of_le (by exact_mod_cast (show n+1 ≤ k+1 by omega)))
    (fun j hj u hu => hRad u hu j (by omega))
  have hP := N.tangential_from_normal
    (N.left.solution.2.2.2.2.1.of_le (by exact_mod_cast hn))
    (N.right.solution.2.2.2.2.1.of_le (by exact_mod_cast hn)) heφ
  have hEq : ∀ u ∈ Icc N.a N.b,
      2*N.left.r (u,N.x0)*((VL^[n] FL) (u,N.x0)-(VR^[n] FR) (u,N.x0)) =
        -partialU DL N.left.r (u,N.x0)*
          ((VL^[n+1] N.left.φ) (u,N.x0)-(VR^[n+1] N.right.φ) (u,N.x0)) := by
    intro u hu
    let p := (u,N.x0)
    have hpL : p ∈ DL := ⟨hu,N.memJ⟩
    have hpR : p ∈ DR := ⟨hu,N.memK⟩
    have hM : ∀ i < n, (VL^[i] FL) p = (VR^[i] FR) p := by
      intro i hi
      exact Ode4.bn08_equal_trace_derivative (hIU u hu) hu
        (fun t ht => heφ (i+1) (by omega) t ht)
        ((hL.1 i (by omega) p hpL).1) ((hR.1 i (by omega) p hpR).1)
    have hleft : auxiliaryJetProduct n (fun i => (VL^[i] N.left.r) p) (fun i => (VL^[i] FL) p) -
        auxiliaryJetProduct n (fun i => (VR^[i] N.right.r) p) (fun i => (VR^[i] FR) p) =
        N.left.r p*((VL^[n] FL) p-(VR^[n] FR) p) := by
      apply auxiliaryJetProduct_top_difference
      · intro i hi; exact hRad u hu i (by omega)
      · exact hM
    have hright1 : auxiliaryJetProduct n (fun i => (VL^[i] (partialU DL N.left.r)) p)
        (fun i => (VL^[i] (VL N.left.φ)) p) -
        auxiliaryJetProduct n (fun i => (VR^[i] (partialU DR N.right.r)) p)
        (fun i => (VR^[i] (VR N.right.φ)) p) =
        partialU DL N.left.r p*((VL^[n+1] N.left.φ) p-(VR^[n+1] N.right.φ) p) := by
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
      apply auxiliaryJetProduct_top_difference
      · intro i hi; exact hA i hi u hu
      · intro i hi
        simpa only [Function.iterate_succ_apply] using heφ (i+1) (by omega) u hu
    have hright2 : auxiliaryJetProduct n (fun i => (VL^[i] (VL N.left.r)) p)
        (fun i => (VL^[i] (partialU DL N.left.φ)) p) =
        auxiliaryJetProduct n (fun i => (VR^[i] (VR N.right.r)) p)
        (fun i => (VR^[i] (partialU DR N.right.φ)) p) := by
      apply auxiliaryJetProduct_congr
      · intro i hi
        simpa only [Function.iterate_succ_apply] using hRad u hu (i+1) (by omega)
      · intro i hi; exact hP i hi u hu
    have hwL := auxiliaryNormal_scalar_hierarchy N.ordJ N.nontrivJ N.left.solution N.left.radius_pos hn hpL
    have hwR := auxiliaryNormal_scalar_hierarchy N.ordK N.nontrivK N.right.solution N.right.radius_pos hn hpR
    dsimp only at hwL hwR
    change 2*N.left.r p*((VL^[n] FL) p-(VR^[n] FR) p) =
      -partialU DL N.left.r p*((VL^[n+1] N.left.φ) p-(VR^[n+1] N.right.φ) p)
    linear_combination hwL-hwR-2*hleft-hright1-hright2
  have hrc := bn08_continuous_trace N.left.solution.2.2.2.1.continuousOn N.memJ
  have hAc := bn08_continuous_trace
    (contDiffOn_partialU N.left.solution.2.1
      (N.left.solution.2.2.2.1.of_le (by norm_cast; have := N.left.solution.1; omega) :
        ContDiffOn ℝ (0+1) N.left.r DL)).continuousOn N.memJ
  exact auxiliaryScalar_multiplier_unique N.ab.le hrc hAc
    (fun u hu => N.left.radius_pos (u,N.x0) ⟨hu,N.memJ⟩)
    (fun u hu => (hL.1 n hn (u,N.x0) ⟨hu,N.memJ⟩).1)
    (fun u hu => (hR.1 n hn (u,N.x0) ⟨hu,N.memK⟩).1) hEq hinit

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040): once the next scalar jet agrees, the next log-lapse jet
has the same derived transport source on both sides. -/
theorem AuxiliaryJetInterface.log_step {k n : ℕ} {Λ : ℝ}
    (N : AuxiliaryJetInterface k Λ) (hn : n+1 ≤ k)
    (heφ : ∀ j ≤ n+1, ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (u,N.x0))
    (heω : ∀ j ≤ n, ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[j] (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (u,N.x0))
    (hinit : ((partialV (Icc N.a N.b ×ˢ N.J))^[n+1]
      (fun p => Real.log (N.left.Ω2 p))) (N.b,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[n+1]
      (fun p => Real.log (N.right.Ω2 p))) (N.b,N.x0)) :
    ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[n+1] (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[n+1] (fun p => Real.log (N.right.Ω2 p))) (u,N.x0) := by
  let DL := Icc N.a N.b ×ˢ N.J
  let DR := Icc N.a N.b ×ˢ N.K
  let VL := partialV DL
  let VR := partialV DR
  let logSourceL := bn08LogSource Λ DL N.left.Ω2 N.left.φ
  let logSourceR := bn08LogSource Λ DR N.right.Ω2 N.right.φ
  have hIn : (Icc N.a N.b).Nontrivial :=
    ⟨N.a,⟨le_rfl,N.ab.le⟩,N.b,⟨N.ab.le,le_rfl⟩,N.ab.ne⟩
  have hL := auxiliaryVanishingJets_transverseDerivatives ordConnected_Icc N.ordJ hIn N.nontrivJ
    N.left.solution N.left.radius_pos
  have hR := auxiliaryVanishingJets_transverseDerivatives ordConnected_Icc N.ordK hIn N.nontrivK
    N.right.solution N.right.radius_pos
  have hP := N.tangential_from_normal
    (N.left.solution.2.2.2.2.1.of_le (by exact_mod_cast hn))
    (N.right.solution.2.2.2.2.1.of_le (by exact_mod_cast hn))
    (fun j hj u hu => heφ j (by omega) u hu)
  have hEq : ∀ u ∈ Icc N.a N.b, (VL^[n] logSourceL) (u,N.x0) = (VR^[n] logSourceR) (u,N.x0) := by
    intro u hu
    let p := (u,N.x0)
    have hpL : p ∈ DL := ⟨hu,N.memJ⟩
    have hpR : p ∈ DR := ⟨hu,N.memK⟩
    have hprod : auxiliaryJetProduct n (fun i => (VL^[i] (partialU DL N.left.φ)) p)
        (fun i => (VL^[i] (VL N.left.φ)) p) =
        auxiliaryJetProduct n (fun i => (VR^[i] (partialU DR N.right.φ)) p)
        (fun i => (VR^[i] (VR N.right.φ)) p) := by
      apply auxiliaryJetProduct_congr
      · intro i hi; exact hP i hi u hu
      · intro i hi
        simpa only [Function.iterate_succ_apply] using heφ (i+1) (by omega) u hu
    have hΩ := N.lapse_from_log (by omega) hu (fun j hj => heω j hj u hu) n le_rfl
    have hwL := auxiliaryNormal_log_hierarchy N.ordJ N.nontrivJ N.left.solution hn hpL
    have hwR := auxiliaryNormal_log_hierarchy N.ordK N.nontrivK N.right.solution hn hpR
    dsimp only at hwL hwR
    change (VL^[n] logSourceL) p = (VR^[n] logSourceR) p
    linear_combination hwL-hwR-hprod+(Λ/2)*hΩ
  apply auxiliaryScalar_unique N.ab.le (α := fun _ => 0)
    (β := fun u => (VL^[n] logSourceL) (u,N.x0)) continuousOn_const _ _ hinit
  · intro u hu
    simpa only [zero_mul,zero_add] using (hL.1 n hn (u,N.x0) ⟨hu,N.memJ⟩).2
  · intro u hu
    rw [zero_mul,zero_add,hEq u hu]
    exact (hR.1 n hn (u,N.x0) ⟨hu,N.memK⟩).2

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(arXiv v1 L.2040), propagation step: the complete triangular induction for all k>=2.
Only the initial scalar/log-lapse jets and the first radius jet are used;
higher radius jets follow from the frozen constraint, at every point. -/
theorem auxiliaryVanishingJets_transport_of_initial {k : ℕ} {Λ : ℝ}
    (N : AuxiliaryJetInterface k Λ)
    (hinitφ : ∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (N.b,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (N.b,N.x0))
    (hinitω : ∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
      (fun p => Real.log (N.left.Ω2 p))) (N.b,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (N.b,N.x0))
    (hinitR : partialV (Icc N.a N.b ×ˢ N.J) N.left.r (N.b,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (N.b,N.x0)) :
    ∀ u ∈ Icc N.a N.b,
      (∀ j ≤ k+1, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.r) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.r) (u,N.x0)) ∧
      (∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
        (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (u,N.x0)) ∧
      (∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (u,N.x0)) := by
  let VL := partialV (Icc N.a N.b ×ˢ N.J)
  let VR := partialV (Icc N.a N.b ×ˢ N.K)
  let ωL := fun p => Real.log (N.left.Ω2 p)
  let ωR := fun p => Real.log (N.right.Ω2 p)
  have hr1 := N.firstRadius hinitR
  have hind : ∀ n, n ≤ k →
      (∀ j ≤ n, ∀ u ∈ Icc N.a N.b, (VL^[j] N.left.φ) (u,N.x0) = (VR^[j] N.right.φ) (u,N.x0)) ∧
      (∀ j ≤ n, ∀ u ∈ Icc N.a N.b, (VL^[j] ωL) (u,N.x0) = (VR^[j] ωR) (u,N.x0)) := by
    intro n
    induction n with
    | zero =>
      intro _
      constructor
      · intro j hj u hu
        have : j=0 := by omega
        subst j
        exact N.scalar u hu
      · intro j hj u hu
        have : j=0 := by omega
        subst j
        exact congrArg Real.log (N.lapse u hu)
    | succ n ih =>
      intro hn
      obtain ⟨eφ,eω⟩ := ih (by omega)
      have eφtop := N.scalar_step hn eφ eω hr1 (hinitφ (n+1) hn)
      have eφfull : ∀ j ≤ n+1, ∀ u ∈ Icc N.a N.b,
          (VL^[j] N.left.φ) (u,N.x0) = (VR^[j] N.right.φ) (u,N.x0) := by
        intro j hj u hu
        by_cases h : j ≤ n
        · exact eφ j h u hu
        · have : j=n+1 := by omega
          subst j
          exact eφtop u hu
      have eωtop := N.log_step hn eφfull eω (hinitω (n+1) hn)
      refine ⟨eφfull,?_⟩
      intro j hj u hu
      by_cases h : j ≤ n
      · exact eω j h u hu
      · have : j=n+1 := by omega
        subst j
        exact eωtop u hu
  obtain ⟨eφ,eω⟩ := hind k le_rfl
  intro u hu
  exact ⟨N.radius_from_lower le_rfl hu (fun j hj => eφ j hj u hu)
      (fun j hj => eω j hj u hu) (hr1 u hu),fun j hj => eω j hj u hu,fun j hj => eφ j hj u hu⟩

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(`main-2026-12-04.tex` L1947–1964, L1971–1973, L1981): the source Taylor
scalar/log-lapse data and the prescribed first radius derivative give all
claimed jets at u=-epsilon and propagate their agreement along V=0, for
all k>=2. In the carrier a=u_in, b=-epsilon, x0=0. Every derivative is a
frozen within-domain partial. No differentiated PDE identity, higher-radius
matching, or common jet ODE is an input to this theorem. -/
theorem auxiliarySolutionsVanishingOnV0_jetsAtUEpsAndTransport {k : ℕ} {Λ : ℝ}
    (N : AuxiliaryJetInterface k Λ) (hzero : N.x0 = 0)
    (hTaylorφ : EqOn (fun v => N.left.φ (N.b,v))
      (Ode.taylorPoly k (fun j => iteratedDerivWithin j
        (fun v => N.right.φ (N.b,v)) N.K 0)) N.J)
    (hTaylorω : EqOn (fun v => Real.log (N.left.Ω2 (N.b,v)))
      (Ode.taylorPoly k (fun j => iteratedDerivWithin j
        (fun v => Real.log (N.right.Ω2 (N.b,v))) N.K 0)) N.J)
    (hinitR : partialV (Icc N.a N.b ×ˢ N.J) N.left.r (N.b,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (N.b,N.x0)) :
    ∀ u ∈ Icc N.a N.b,
      (∀ j ≤ k+1, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.r) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.r) (u,N.x0)) ∧
      (∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
        (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (u,N.x0)) ∧
      (∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (u,N.x0)) := by
  have hb : N.b ∈ Icc N.a N.b := ⟨N.ab.le,le_rfl⟩
  have hJ := Calc.uniqueDiffOn_of_ordConnected N.ordJ N.nontrivJ
  have hK := Calc.uniqueDiffOn_of_ordConnected N.ordK N.nontrivK
  have hωL : ContDiffOn ℝ k (fun p => Real.log (N.left.Ω2 p)) (Icc N.a N.b ×ˢ N.J) :=
    N.left.solution.2.2.1.log (fun p hp => (N.left.solution.2.2.2.2.2.1 p hp).ne')
  have hωR : ContDiffOn ℝ k (fun p => Real.log (N.right.Ω2 p)) (Icc N.a N.b ×ˢ N.K) :=
    N.right.solution.2.2.1.log (fun p hp => (N.right.solution.2.2.2.2.2.1 p hp).ne')
  have matchTaylor {f g : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ k f (Icc N.a N.b ×ˢ N.J))
      (hg : ContDiffOn ℝ k g (Icc N.a N.b ×ˢ N.K))
      (he : EqOn (fun v => f (N.b,v)) (Ode.taylorPoly k
        (fun j => iteratedDerivWithin j (fun v => g (N.b,v)) N.K 0)) N.J) :
      ∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] f) (N.b,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] g) (N.b,N.x0) := by
    intro j hj
    rw [GGGou2.iterate_partialV_edge hJ N.left.solution.2.1 hb j
        (hf.of_le (by exact_mod_cast hj)) N.x0 N.memJ,
      GGGou2.iterate_partialV_edge hK N.right.solution.2.1 hb j
        (hg.of_le (by exact_mod_cast hj)) N.x0 N.memK,
      iteratedDerivWithin_congr he N.memJ,hzero]
    exact auxiliaryVanishingJets_taylorInitial hJ (hzero ▸ N.memJ) k _ hj
  exact auxiliaryVanishingJets_transport_of_initial N
    (matchTaylor N.left.solution.2.2.2.2.1 N.right.solution.2.2.2.2.1 hTaylorφ)
    (matchTaylor hωL hωR hTaylorω) hinitR

end CriticalCollapse.Bnc04b
