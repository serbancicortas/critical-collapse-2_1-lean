module

public import CriticalCollapse.Proofs.BnChainD.BulkSourceRows
public import CriticalCollapse.Proofs.BnChainD.BulkLipschitzRows
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.GtCore148.HigherRay
public import CriticalCollapse.Proofs.GtCore148.HigherForcing
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter GtCt14 Loc4b GGGou2 CtxHol

/-- Graph node BNC09-07. The two Raychaudhuri
constraints and the radius wave equation bound every ordered third
radius jet using only second-order field bounds. This estimate is
valid on the closed carrier, including the zero-radius centre. -/
theorem bnc0907_radius_third_bound_from_constraints {D : Set (ℝ × ℝ)}
    {Λ C : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hC : 0 ≤ C) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D))
    (hΩ : JetDist 2 D Ω (fun _ => 0) C)
    (hr : JetDist 2 D r (fun _ => 0) C)
    (hφ : JetDist 2 D φ (fun _ => 0) C)
    (hω : JetDist 2 D (fun p => Real.log (Ω p)) (fun _ => 0) C) :
    JetDist 3 D r (fun _ => 0) (C + 2*C^2 + 4*C^3 + |Λ| *C^2) := by
  let ω := fun p => Real.log (Ω p)
  let B := C + 2*C^2 + 4*C^3 + |Λ| *C^2
  have hcB : C ≤ B := by
    dsimp [B]
    have h₁ : 0 ≤ 4*C^3 := by positivity
    have h₂ : 0 ≤ |Λ| *C^2 := by positivity
    linarith [sq_nonneg C]
  have hpB : (2 : ℝ)^1*C*C + 2^1*C*(2^1*C*C) ≤ B := by
    dsimp [B]
    have h : 0 ≤ |Λ| *C^2 := by positivity
    nlinarith
  have hmB : |Λ/2| *(2*C*C) ≤ B := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [B]
    have h : 0 ≤ 4*C^3 := by positivity
    nlinarith [sq_nonneg C]
  have hu := hs.2.1
  have cΩ : ContDiffOn ℝ 2 Ω D := hs.2.2.1.of_le (by norm_num)
  have cr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have cφ : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have cω : ContDiffOn ℝ 2 ω D := cΩ.log
    (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  obtain ⟨pureU,pureV⟩ := GtCore148.gt22_rayJets_uniform 1 C hC hs cr cω cφ hr hω hφ
  have mixed : JetDist 1 D (partialU D (partialV D r)) (fun _ => 0) B := by
    have cΩ₁ := cΩ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    have cr₁ := cr.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    have m := jetBound_mul hu hC hC cΩ₁ cr₁ hΩ.lower hr.lower
    have hb : JetDist 1 D (fun p => (Λ/2)*(Ω p*r p)) (fun _ => 0)
        (|Λ/2| *(2*C*C)) := by
      simpa only [mul_zero,pow_one] using
        jetDist_const_mul hu (cΩ₁.mul cr₁) contDiffOn_const m (Λ/2)
    refine JetDist.congr ?_ (fun _ _ => rfl) (hb.mono hmB)
    · intro p hp
      linarith [(hs.2.2.2.2.2.2 p hp).2.1]
  have reverse : JetDist 1 D (partialV D (partialU D r)) (fun _ => 0) B := by
    refine JetDist.congr ?_ (fun _ _ => rfl) mixed
    · intro p hp
      have he := wordPartial_eq_canonical hu hcl [false,true] cr (by simp) hp
      simpa [wordPartial,Function.iterate_succ_apply] using he.symm
  rw [jetDist_zero_succ]
  change (∀ p ∈ D, |r p| ≤ B) ∧ _
  refine ⟨fun p hp => (by simpa only [sub_zero] using hr.zero p hp : |r p| ≤ C).trans hcB,
    jetDist_zero_succ.mpr ⟨?_,pureU.mono hpB,reverse⟩,
    jetDist_zero_succ.mpr ⟨?_,mixed,pureV.mono hpB⟩⟩
  · intro p hp
    simpa [pd] using ((hr.pd_zero true).zero p hp).trans hcB
  · intro p hp
    simpa [pd] using ((hr.pd_zero false).zero p hp).trans hcB


/-- Graph node BNC09-07. A lapse lower bound
converts physical squared-lapse bounds into all logarithmic jets
through order two, with one constant for every carrier and field. -/
theorem bnc0907_log_lapse_second_bound {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) :
    ∃ B ≥ C, ∀ (D : Set (ℝ × ℝ)) (Ω : ℝ × ℝ → ℝ), UniqueDiffOn ℝ D →
      ContDiffOn ℝ 2 Ω D → JetDist 2 D Ω (fun _ => 0) C →
      (∀ p ∈ D, m ≤ Ω p) → JetDist 2 D (fun p => Real.log (Ω p)) (fun _ => 0) B := by
  obtain ⟨K,hK,hinv⟩ := GtCore148.gt22_inverseJets_uniform 1 m C hm hC
  let B := C + (|Real.log m| + |Real.log C|) + 2^1*K*C
  have hprod : 0 ≤ (2 : ℝ)^1*K*C := by positivity
  have hCK : 2^1*K*C ≤ B := by dsimp [B]; linarith [abs_nonneg (Real.log m), abs_nonneg (Real.log C)]
  refine ⟨B,by dsimp [B]; linarith [abs_nonneg (Real.log m), abs_nonneg (Real.log C)],?_⟩
  intro D Ω hD hΩ hjet hlo
  have hpos p hp := hm.trans_le (hlo p hp)
  have hne p hp := (hpos p hp).ne'
  have cf := hΩ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hi := hinv D hD Ω cf hjet.lower hlo
  have hzero (p : ℝ × ℝ) (hp : p ∈ D) : |Real.log (Ω p)| ≤ B := by
    have hupper : Ω p ≤ C := (le_abs_self _).trans (by simpa only [sub_zero] using hjet.zero p hp)
    have hl := Real.strictMonoOn_log.monotoneOn hm (hpos p hp) (hlo p hp)
    have hu := Real.strictMonoOn_log.monotoneOn (hpos p hp) ((hpos p hp).trans_le hupper) hupper
    dsimp [B]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log m),abs_nonneg (Real.log C)],
      by linarith [le_abs_self (Real.log C),abs_nonneg (Real.log m)]⟩
  have hd (b : Bool) : JetDist 1 D (pd D b (fun p => Real.log (Ω p))) (fun _ => 0) B := by
    have hp := jetBound_mul hD hK hC (cf.inv hne) (pd_contDiffOn hD hΩ b) hi (hjet.pd_zero b)
    refine JetDist.congr ?_ (fun _ _ => rfl) (hp.mono hCK)
    intro p hp
    have he := fderivWithin.log (hΩ.differentiableOn (by norm_num) p hp) (hne p hp) (hD p hp)
    cases b <;> simp [pd,partialU,partialV,he]
  rw [jetDist_zero_succ]
  exact ⟨hzero,by simpa [pd] using hd true,by simpa [pd] using hd false⟩

/-- Graph node BNC09-07. On any closed bulk
carrier with the two positive lower bounds, physical second jets
already control the higher radius rows and both first derivatives
of the scalar wave source. The uniform estimate is chosen before
the carrier and solution. -/
theorem bnc0907_bulk_constraint_rows {Λ m ρ C : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ B ≥ C, ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
      (∀ p ∈ D, m ≤ Ω p) → (∀ p ∈ D, ρ ≤ r p) →
      JetDist 2 D Ω (fun _ => 0) C → JetDist 2 D r (fun _ => 0) C →
      JetDist 2 D φ (fun _ => 0) C →
      JetDist 2 D (fun p => Real.log (Ω p)) (fun _ => 0) B ∧
      JetDist 3 D r (fun _ => 0) B ∧
      JetDist 1 D (partialU D (partialV D φ)) (fun _ => 0) B := by
  obtain ⟨L,hCL,hlog⟩ := bnc0907_log_lapse_second_bound hm hC
  have hL := hC.trans hCL
  obtain ⟨F,_,hforce⟩ := GtCore148.gt22_forcingJets_uniform 1 Λ ρ L hρ hL
  let R := L + 2*L^2 + 4*L^3 + |Λ| *L^2
  let B := max R F
  have hLR : L ≤ R := by
    dsimp [R]
    have h₁ : 0 ≤ 4*L^3 := by positivity
    have h₂ : 0 ≤ |Λ| *L^2 := by positivity
    linarith [sq_nonneg L]
  have hLB : L ≤ B := hLR.trans (le_max_left _ _)
  refine ⟨B,hCL.trans hLB,?_⟩
  intro D Ω r φ hs hcl hΩmin hrmin hΩ hr hφ
  let ω := fun p => Real.log (Ω p)
  have cΩ : ContDiffOn ℝ 2 Ω D := hs.2.2.1.of_le (by norm_num)
  have bω := hlog D Ω hs.2.1 cΩ hΩ hΩmin
  have r3 := bnc0907_radius_third_bound_from_constraints hL hs hcl
    (hΩ.mono hCL) (hr.mono hCL) (hφ.mono hCL) bω
  have cω : ContDiffOn ℝ 1 ω D := (cΩ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).log
    (fun p hp => (hm.trans_le (hΩmin p hp)).ne')
  have hexp (p : ℝ × ℝ) (hp : p ∈ D) : Real.exp (ω p) ≤ L := by
    rw [show Real.exp (ω p) = Ω p from Real.exp_log (hm.trans_le (hΩmin p hp))]
    exact (le_abs_self _).trans ((by simpa only [sub_zero] using hΩ.zero p hp : |Ω p| ≤ C).trans hCL)
  have bforce := (hforce D hs.2.1 r ω φ
    (hs.2.2.2.1.of_le (by norm_num)) cω (hs.2.2.2.2.1.of_le (by norm_num))
    (hr.mono hCL) bω.lower (hφ.mono hCL) hrmin hexp).1
  have he : EqOn (phiForcing D r φ) (partialU D (partialV D φ)) D := by
    intro p hp
    unfold phiForcing
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
      (hρ.trans_le (hrmin p hp)).ne')).mpr
    nlinarith [(hs.2.2.2.2.2.2 p hp).1]
  exact ⟨bω.mono hLB,r3.mono (le_max_left _ _),
    JetDist.congr he (fun _ _ => rfl) (bforce.mono (le_max_right _ _))⟩


/-- Graph node BNC09-07. On each closed convex
bulk strip, the actual transported scalar and log-lapse jets share
a modulus from the physical second-jet bounds, positive gaps and
the two starting-curve limits. The higher source rows are derived
from the equations inside the estimate. -/
theorem bnc0907_bulk_transport_of_second_bounds {a b H δ m ρ C Λ : ℝ}
    {D : ℕ → Set (ℝ × ℝ)} {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n))
    (hconv : ∀ n, Convex ℝ (D n)) (hcl : ∀ n, D n ⊆ closure (interior (D n)))
    (hmap : ∀ n, ∀ u ∈ Icc a b, MapsTo (fun t => (u,u+δ+t)) (Icc 0 H) (D n))
    (hlapse : ∀ n, ∀ p ∈ D n, m ≤ Ω n p)
    (hrad : ∀ n, ∀ p ∈ D n, ρ ≤ r n p)
    (hΩ : ∀ n, JetDist 2 (D n) (Ω n) (fun _ => 0) C)
    (hr : ∀ n, JetDist 2 (D n) (r n) (fun _ => 0) C)
    (hφ : ∀ n, JetDist 2 (D n) (φ n) (fun _ => 0) C)
    {initialφ initialω : ℝ → ℝ}
    (lφ : TendstoUniformlyOn
      (fun n u => partialU (D n) (partialU (D n) (φ n)) (u,u+δ))
      initialφ atTop (Icc a b))
    (lω : TendstoUniformlyOn
      (fun n u => partialU (D n) (partialU (D n) (fun q => Real.log (Ω n q))) (u,u+δ))
      initialω atTop (Icc a b)) :
    ∀ ε > 0, ∃ η > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < η →
      |partialU (D n) (partialU (D n) (φ n)) (p.1,p.1+δ+p.2) -
        partialU (D n) (partialU (D n) (φ n)) (q.1,q.1+δ+q.2)| < ε ∧
      |partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (p.1,p.1+δ+p.2) -
        partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (q.1,q.1+δ+q.2)| < ε := by
  obtain ⟨B,hCB,hB⟩ := bnc0907_bulk_constraint_rows (Λ := Λ) hm hρ hC
  have hb (n : ℕ) := hB (D n) (Ω n) (r n) (φ n) (hs n) (hcl n)
    (hlapse n) (hrad n) (hΩ n) (hr n) (hφ n)
  have hthird (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ D n) :
      |partialU (D n) (partialU (D n) (partialU (D n) (r n))) p| ≤ B ∧
      |partialU (D n) (partialV (D n) (partialV (D n) (r n))) p| ≤ B ∧
      |partialU (D n) (partialV (D n) (partialV (D n) (φ n))) p| ≤ B := by
    have hrUUU := GtCore148.gt22_words_of_jetDist [true,true,true] (hb n).2.1 (by decide) p hp
    have hrUVV := GtCore148.gt22_words_of_jetDist [true,false,false] (hb n).2.1 (by decide) p hp
    have hmix := GtCore148.gt22_words_of_jetDist [false] (hb n).2.2 (by decide) p hp
    have he := wordPartial_eq_canonical (hs n).2.1 (hcl n) [false,true,false]
      (hs n).2.2.2.2.1 (by simp) hp
    have he' : partialV (D n) (partialU (D n) (partialV (D n) (φ n))) p =
        partialU (D n) (partialV (D n) (partialV (D n) (φ n))) p := by
      simpa [wordPartial,Function.iterate_succ_apply] using he
    refine ⟨hrUUU,hrUVV,?_⟩
    rw [← he']
    exact hmix
  have hsecond (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc 0 H) :
      |partialU (D n) (partialU (D n) (φ n)) (p.1,p.1+δ+p.2)| ≤ B ∧
      |partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z)))
        (p.1,p.1+δ+p.2)| ≤ B := by
    have hmem := hmap n p.1 hp.1 hp.2
    exact ⟨(GtCore148.gt22_words_of_jetDist [true,true] (hφ n) (by decide) _ hmem).trans hCB,
      GtCore148.gt22_words_of_jetDist [true,true] (hb n).1 (by decide) _ hmem⟩
  have hB₀ := hC.trans hCB
  obtain ⟨transportφ,transportω⟩ := bnc0907_bulk_from_source_rows hρ hB₀ hB₀ hs hconv hcl hmap hrad
    (fun n => (hΩ n).mono hCB) (fun n => (hr n).mono hCB) (fun n => (hφ n).mono hCB)
    hthird hsecond lφ lω
  intro ε hε
  obtain ⟨ηφ,hηφ,hφmod⟩ := transportφ ε hε
  obtain ⟨ηω,hηω,hωmod⟩ := transportω ε hε
  refine ⟨min ηφ ηω, lt_min hηφ hηω,?_⟩
  intro n p hp q hq hdist
  exact ⟨hφmod n p hp q hq (hdist.trans_le (min_le_left _ _)),
    hωmod n p hp q hq (hdist.trans_le (min_le_right _ _))⟩


/-- Graph node BNC09-07. The seven bulk
Lipschitz rows follow on closed convex bulk pieces from second
physical jets and just the two pure outgoing third rows. The
same constant works on all pieces with the given bounds. -/
theorem bnc0907_bulk_lipschitz_of_outgoing_rows {Λ m ρ C : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ L : NNReal, ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ D Ω r φ → Convex ℝ D → D ⊆ closure (interior D) →
      (∀ p ∈ D, m ≤ Ω p) → (∀ p ∈ D, ρ ≤ r p) →
      JetDist 2 D Ω (fun _ => 0) C → JetDist 2 D r (fun _ => 0) C →
      JetDist 2 D φ (fun _ => 0) C →
      (∀ p ∈ D, |partialV D (partialV D (partialV D φ)) p| ≤ C ∧
        |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p| ≤ C) →
      LipschitzOnWith L (partialV D (partialV D φ)) D ∧
      LipschitzOnWith L (partialV D (partialV D (fun q => Real.log (Ω q)))) D ∧
      LipschitzOnWith L (partialU D (partialV D (fun q => Real.log (Ω q)))) D ∧
      LipschitzOnWith L (phiForcing D r φ) D ∧
      LipschitzOnWith L (partialU D (partialU D r)) D ∧
      LipschitzOnWith L (partialU D (partialV D r)) D ∧
      LipschitzOnWith L (partialV D (partialV D r)) D := by
  obtain ⟨B,hCB,hB⟩ := bnc0907_bulk_constraint_rows (Λ := Λ) hm hρ hC
  have hB₀ := hC.trans hCB
  let A := max (1+B+3*B^2/ρ+|Λ| * B^2) (max B (2*B*B+|Λ/2| *B))
  have hA : 0 ≤ A := hB₀.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨⟨2*A,by positivity⟩,?_⟩
  intro D Ω r φ hs hconv hcl hΩmin hrmin hΩ hr hφ hout
  obtain ⟨bω,br,bG⟩ := hB D Ω r φ hs hcl hΩmin hrmin hΩ hr hφ
  have hthird (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialU D (partialU D r)) p| ≤ B ∧
      |partialU D (partialV D (partialV D r)) p| ≤ B ∧
      |partialV D (partialV D (partialV D r)) p| ≤ B ∧
      |partialU D (partialV D (partialV D φ)) p| ≤ B ∧
      |partialV D (partialV D (partialV D φ)) p| ≤ B ∧
      |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p| ≤ B := by
    have hmix := GtCore148.gt22_words_of_jetDist [false] bG (by decide) p hp
    have he := wordPartial_eq_canonical hs.2.1 hcl [false,true,false]
      hs.2.2.2.2.1 (by simp) hp
    have he' : partialV D (partialU D (partialV D φ)) p =
        partialU D (partialV D (partialV D φ)) p := by
      simpa [wordPartial,Function.iterate_succ_apply] using he
    refine ⟨GtCore148.gt22_words_of_jetDist [true,true,true] br (by decide) p hp,
      GtCore148.gt22_words_of_jetDist [true,false,false] br (by decide) p hp,
      GtCore148.gt22_words_of_jetDist [false,false,false] br (by decide) p hp,
      ?_,(hout p hp).1.trans hCB,(hout p hp).2.trans hCB⟩
    rw [← he']
    exact hmix
  exact bnc0907_all_lipschitz_rows hconv hB₀ hρ hs hcl hrmin (hΩ.mono hCB)
    (hr.mono hCB) (hφ.mono hCB) bω hthird

end CriticalCollapse.BnChainD
