module

public import CriticalCollapse.Proofs.BnChainC.HigherCentreLapse
public import CriticalCollapse.Proofs.BnChainC.SecondTransport
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set CentreExt DoubleNull

/-- Graph node BNC-08#steps-1-3, off-centre radius lower bound
: the positive source radial slope
and zero centre radius imply r(u,v) >= m (v-u), hence a uniform
positive radius off the prescribed near-centre neighbourhood. -/
theorem bnc08_radius_from_centre {Λ u b m : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hub : u < b) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hm : MapsTo (fun v : ℝ => (u,v)) (Icc u b) D)
    (hzero : r (u,u)=0)
    (hslope : ∀ v ∈ Icc u b, m ≤ partialV D r (u,v)) :
    ∀ v ∈ Icc u b, m*(v-u) ≤ r (u,v) := by
  have reg : ContDiffOn ℝ 1 (fun v => r (u,v)) (Icc u b) :=
    (hs.2.2.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hm
  have hderiv (v : ℝ) (hv : v ∈ Icc u b) :
      derivWithin (fun x => r (u,x)) (Icc u b) v=partialV D r (u,v) :=
    (bnc08_vertical_derivative
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hm hv)) hm).derivWithin
        (uniqueDiffOn_Icc hub v hv)
  intro v hv
  have he := (convex_Icc u b).mul_sub_le_image_sub_of_le_deriv reg.continuousOn
    ((reg.differentiableOn one_ne_zero).mono interior_subset)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),hderiv x ⟨hx.1.le,hx.2.le⟩]
      exact hslope x ⟨hx.1.le,hx.2.le⟩)
    u (show u ∈ Icc u b from ⟨le_rfl,hub.le⟩) v hv hv.1
  simpa only [hzero,sub_zero] using he

/-- Graph node BNC-08#steps-1-3, centre datum in the actual domain
: the derived centre
value a' squared/4-Lambda/2 transfers from the centre triangle to
the ambient backward-domain second derivative, also at endpoints. -/
theorem bnc08_second_lapse_centre_initial {Λ lo hi t da : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hlohi : lo < hi) (ht : t ∈ Icc lo hi)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hTD : centreTriangle lo hi ⊆ D)
    (hnorm : Model2.IsCenterNormalized (centreTriangle lo hi) r)
    (hΩ : ∀ s ∈ Icc lo hi, Ω (s,s)=1)
    (htrace : ∀ s ∈ Icc lo hi, φ (s,s)=F s)
    (hd : HasDerivWithinAt F da (Icc lo hi) t) :
    partialU D (partialU D (fun p => Real.log (Ω p))) (t,t)=da^2/4-Λ/2 := by
  have hT := uniqueDiffOn_centreTriangle hlohi
  have hsT := Model2.isDoubleNullSolution_mono hs hTD hT
  have cw : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D :=
    (hs.2.2.1.of_le (by norm_num)).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hp : (t,t) ∈ centreTriangle lo hi := ⟨ht.1,le_rfl,ht.2⟩
  have he := GtCore148.gt22_words_subset hTD hT hs.2.1 [true,true] cw hp
  change partialU (centreTriangle lo hi) (partialU (centreTriangle lo hi)
      (fun p => Real.log (Ω p))) (t,t) =
    partialU D (partialU D (fun p => Real.log (Ω p))) (t,t) at he
  rw [← he]
  exact bnc08_centre_lapse_datum hlohi hsT hnorm hΩ htrace ht hd

/-- Graph node BNC-08#steps-1-3, actual lapse transport
: the commuted frozen lapse equation
has no inverse-radius term. Its source is bounded by second scalar
and first/mixed jets, and is integrated on the whole closed vertical
segment. No transport identity is assumed. -/
theorem bnc08_second_lapse_transport {Λ u a b A C L : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hC : 0 ≤ C) (hL : b-a ≤ L)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D))
    (hm : MapsTo (fun v : ℝ => (u,v)) (Icc a b) D)
    (hinit : |partialU D (partialU D (fun p => Real.log (Ω p))) (u,a)| ≤ A)
    (hrows : ∀ v ∈ Icc a b,
      |partialU D (partialU D φ) (u,v)| ≤ C ∧ |partialV D φ (u,v)| ≤ C ∧
      |partialU D φ (u,v)| ≤ C ∧ |partialU D (partialV D φ) (u,v)| ≤ C ∧
      |partialU D Ω (u,v)| ≤ C) :
    ∀ v ∈ Icc a b,
      |partialU D (partialU D (fun p => Real.log (Ω p))) (u,v)| ≤
        A+(2*C^2+|Λ|/2*C)*L := by
  let ω := fun p => Real.log (Ω p)
  let source := fun v => -(partialU D (partialU D φ) (u,v)*partialV D φ (u,v)+
    partialU D φ (u,v)*partialU D (partialV D φ) (u,v))+Λ/2*partialU D Ω (u,v)
  have cω : ContDiffOn ℝ 3 ω D := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have reg := contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) cω hs.2.1) hs.2.1
  have hd : ∀ v ∈ Icc a b, HasDerivWithinAt
      (fun v => partialU D (partialU D ω) (u,v)) (source v) (Icc a b) v := by
    intro v hv
    have hp := hm hv
    have he := GGGou2.wordPartial_eq_canonical hs.2.1 hcl [false,true,true] cω (by simp) hp
    have he' : partialV D (partialU D (partialU D ω)) (u,v)=
        partialU D (partialU D (partialV D ω)) (u,v) := by
      simpa [GGGou2.wordPartial,Function.iterate_succ_apply] using he
    have hder := bnc08_vertical_derivative (reg.differentiableOn one_ne_zero _ hp) hm
    rw [he',bnc08_lapse_uuv hs hp] at hder
    exact hder
  have hb : ∀ v ∈ Icc a b, ‖source v‖ ≤ 2*C^2+|Λ|/2*C := by
    intro v hv
    obtain ⟨hpp,hpv,hpu,hpuv,hΩu⟩ := hrows v hv
    simp only [Real.norm_eq_abs]
    dsimp only [source]
    calc
      _ ≤ |partialU D (partialU D φ) (u,v)| * |partialV D φ (u,v)|+
          |partialU D φ (u,v)| * |partialU D (partialV D φ) (u,v)|+
          |Λ|/2*|partialU D Ω (u,v)| := by
        grw [abs_add_le,abs_neg,abs_add_le]
        norm_num [abs_mul,abs_div]
      _ ≤ C*C+C*C+|Λ|/2*C := by gcongr
      _ = 2*C^2+|Λ|/2*C := by ring
  intro v hv
  have ha : a ≤ b := hv.1.trans hv.2
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc a b)
    (show a ∈ Icc a b from ⟨le_rfl,ha⟩) hv
  simp only [Real.norm_eq_abs] at he
  have hdist : |v-a| ≤ L := by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]
  calc
    _ ≤ |partialU D (partialU D ω) (u,v)-partialU D (partialU D ω) (u,a)|+
        |partialU D (partialU D ω) (u,a)| := by
      simpa using abs_add_le
        (partialU D (partialU D ω) (u,v)-partialU D (partialU D ω) (u,a))
        (partialU D (partialU D ω) (u,a))
    _ ≤ (2*C^2+|Λ|/2*C)*|v-a|+A := add_le_add he hinit
    _ ≤ A+(2*C^2+|Λ|/2*C)*L := by
      have hB : 0 ≤ 2*C^2+|Λ|/2*C := by positivity
      nlinarith

end CriticalCollapse.BnChainC
