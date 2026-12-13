module

public import CriticalCollapse.Proofs.BnChainB.FirstU
public import CriticalCollapse.Proofs.BnChainB.Algebra
public import CriticalCollapse.Proofs.BnChainB.Zeroth
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-U1, radius partial bound on the actual source
solution (BNCD-CLOSE §3.4 U1-r). The full-domain derivatives are
restricted along centre-starting rays and the radius wave equation is
used before estimating. -/
theorem bncdU1_radius_bound {Λ M L : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hM : 0 ≤ M)
    (hgeom : ∀ p ∈ D, p.1 ≤ p.2 ∧ p.2-p.1 ≤ L ∧
      ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ D)
    (hcentre : ∀ p ∈ D, partialU D r (p.1,p.1) = -1/2)
    (hsize : ∀ p ∈ D, 0 ≤ Ω p ∧ Ω p ≤ M ∧ 0 ≤ r p ∧ r p ≤ M) :
    ∀ p ∈ D, |partialU D r p| ≤ 1/2+(|Λ|/2)*M^2*L := by
  have hD := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hur : ContDiffOn ℝ 1 (partialU D r) D := Calc.contDiffOn_partialU hD hr2
  intro p hp
  have hg := hgeom p hp
  apply bncdZ_scalar_bound hur hg.1 hg.2.1 (by positivity)
    (by rw [hcentre p hp]; norm_num) hg.2.2
  intro s hs
  have hq := hg.2.2 s hs
  have hz := hsize _ hq
  have he := (hsol.2.2.2.2.2.2 _ hq).2.1
  rw [Calc.partialV_partialU_comm hD hcl hr2 hq]
  have he' : partialU D (partialV D r) (p.1,s) = (Λ/2)*Ω (p.1,s)*r (p.1,s) := by linarith
  rw [he',abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg hz.1,abs_of_nonneg hz.2.2.1]
  calc
    _ ≤ (|Λ|/2)*M*M :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz.2.1 (by positivity)) hz.2.2.2
        hz.2.2.1 (by positivity)
    _ = (|Λ|/2)*M^2 := by ring

/-- Graph node BNCD-U1, log-lapse partial bound on the actual source
solution (BNCD-CLOSE §3.4 U1-omega). The centre value is obtained from
the source Ray equations and normalized centre trace. -/
theorem bncdU1_log_lapse_bound {Λ M A L : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRC : BPIds2.RegularCentre Λ D Ω r φ)
    (hnorm : ∀ t : ℝ, (t,t) ∈ D → Ω (t,t) = 1)
    (hgeom : ∀ p ∈ D, p.1 ≤ p.2 ∧ p.2-p.1 ≤ L ∧
      ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ D)
    (hsize : ∀ p ∈ D, 0 ≤ Ω p ∧ Ω p ≤ M ∧
      |partialU D φ p| ≤ A ∧ |partialV D φ p| ≤ M) :
    ∀ p ∈ D, |partialU D (fun q => Real.log (Ω q)) p| ≤
      (A*M+|Λ| *M/2)*L := by
  have hD := hsol.2.1
  have hell : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hell2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D := hell.of_le (by norm_num)
  have huell : ContDiffOn ℝ 1 (partialU D (fun q => Real.log (Ω q))) D :=
    Calc.contDiffOn_partialU hD hell2
  intro p hp
  have hg := hgeom p hp
  have hc := (bncdU1_centre_lapse_zero hsol hRC hnorm
    (hg.2.2 p.1 ⟨le_rfl,hg.1⟩) (hcl (hg.2.2 p.1 ⟨le_rfl,hg.1⟩))).1
  have hb := bncdZ_scalar_bound huell hg.1 hg.2.1
    (show 0 ≤ A*M+|Λ| *M/2 by positivity)
    (show |partialU D (fun q => Real.log (Ω q)) (p.1,p.1)| ≤ 0 by rw [hc]; simp)
    hg.2.2 (fun s hs => ?_)
  · simpa only [zero_add] using hb
  have hq := hg.2.2 s hs
  have hz := hsize _ hq
  rw [Calc.partialV_partialU_comm hD hcl hell2 hq]
  have he := (hsol.2.2.2.2.2.2 _ hq).2.2.1
  have he' : partialU D (partialV D (fun q => Real.log (Ω q))) (p.1,s) =
      -partialU D φ (p.1,s)*partialV D φ (p.1,s)+(Λ/2)*Ω (p.1,s) := by linarith
  rw [he']
  calc
    _ ≤ |-partialU D φ (p.1,s)*partialV D φ (p.1,s)|+|(Λ/2)*Ω (p.1,s)| := abs_add_le _ _
    _ ≤ A*M+(|Λ|/2)*M := by
      simp only [abs_mul,abs_neg,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_nonneg hz.1]
      exact add_le_add (mul_le_mul hz.2.2.1 hz.2.2.2 (abs_nonneg _) hA)
        (mul_le_mul_of_nonneg_left hz.2.1 (by positivity))
    _ = A*M+|Λ| *M/2 := by ring

/-- Graph node BNCD-U1, actual scalar transport on a centre ray
(BNCD-CLOSE §3.4 U1-phi). The frozen scalar equation is restricted
to the ray and yields the singular comparison input internally. -/
theorem bncdU1_scalar_ray {Λ u X m A B : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (huX : u < X)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hseg : ∀ s ∈ Icc u X, (u,s) ∈ D) (hrzero : r (u,u) = 0)
    (hrlower : ∀ s ∈ Icc u X, m*(s-u) ≤ r (u,s))
    (hur : ∀ s ∈ Icc u X, |partialU D r (u,s)| ≤ A)
    (hpv : ∀ s ∈ Icc u X, |partialV D φ (u,s)| ≤ B) :
    ∀ s ∈ Icc u X, |partialU D φ (u,s)| ≤ A*B/m := by
  have hD := hsol.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have huφ1 : ContDiffOn ℝ 1 (partialU D φ) D := Calc.contDiffOn_partialU hD hφ2
  let H := X-u
  let path := fun s : ℝ => (u,u+s)
  have hpath : MapsTo path (Icc 0 H) D := by
    intro s hs
    apply hseg (u+s)
    dsimp [H] at hs
    constructor <;> linarith [hs.1,hs.2]
  have hpathC : ContDiffOn ℝ 1 path (Icc 0 H) :=
    contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)
  have hline (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f D)
      (s : ℝ) (hs : s ∈ Ioo 0 H) :
      deriv (fun t => f (path t)) s = partialV D f (path s) := by
    have hp := hpath ⟨hs.1.le,hs.2.le⟩
    have hdpath : HasDerivWithinAt path ((0 : ℝ),1) (Icc 0 H) s := by
      convert (hasDerivWithinAt_const s (Icc 0 H) u).prodMk
        ((hasDerivWithinAt_const s (Icc 0 H) u).add (hasDerivWithinAt_id s (Icc 0 H))) using 1 <;>
        simp [path]
    have hd := (hf.differentiableOn (by norm_num) _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt
      s hdpath hpath
    exact (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
  have hbound := bncdU1_scalar_transport (H := H) (r := fun s => r (path s))
    (ψ := fun s => partialU D φ (path s))
    (ur := fun s => partialU D r (path s)) (pv := fun s => partialV D φ (path s))
    (sub_pos.mpr huX) hm hA hB (hr1.comp hpathC hpath) (huφ1.comp hpathC hpath)
    (by simpa only [path,add_zero] using hrzero)
    (fun s hs => by
      have hh := hrlower (u+s) (by dsimp [H] at hs; constructor <;> linarith [hs.1,hs.2])
      simpa only [path,add_sub_cancel_left] using hh)
    (fun s hs => hur (u+s) (by dsimp [H] at hs; constructor <;> linarith [hs.1,hs.2]))
    (fun s hs => hpv (u+s) (by dsimp [H] at hs; constructor <;> linarith [hs.1,hs.2]))
    (fun s hs => by
      rw [hline _ huφ1 s hs,hline _ hr1 s hs,
        Calc.partialV_partialU_comm hD hcl hφ2 (hpath ⟨hs.1.le,hs.2.le⟩)]
      have he := (hsol.2.2.2.2.2.2 _ (hpath ⟨hs.1.le,hs.2.le⟩)).1
      linarith)
  intro s hs
  have hh := hbound (s-u) (by dsimp [H]; constructor <;> linarith [hs.1,hs.2])
  simpa only [path,add_sub_cancel] using hh

/-- Graph node BNCD-U1, actual-solution analytic closure
(BNCD-CLOSE §3.4). Both R clauses and its off-centre consequence, and
all Z clauses including the scalar value, are retained. The constant
is independent of the solution once m, M, L and Lambda are fixed.
Original regional and chart predecessor instantiation remains separate. -/
theorem bncdU1_of_bounds (Λ m M L : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hL : 0 ≤ L) :
    ∃ C > 0, ∀ (X : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ D Ω r φ →
      D ⊆ closure (interior D) → BPIds2.RegularCentre Λ D Ω r φ →
      (∀ t : ℝ, (t,t) ∈ D → Ω (t,t) = 1) →
      (∀ p ∈ D, p.1 < X ∧ p.2 ≤ X ∧ X-p.1 ≤ L ∧
        ∀ s ∈ Icc p.1 X, (p.1,s) ∈ D) →
      (∀ p ∈ D, m ≤ partialV D r p ∧ m*(p.2-p.1) ≤ r p ∧
        ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r p) →
      (∀ p ∈ D, M⁻¹ ≤ Ω p ∧ Ω p ≤ M ∧ 0 ≤ r p ∧ r p ≤ M ∧
        |partialV D r p|+|partialV D φ p|+
          |partialV D (fun q => Real.log (Ω q)) p|+|φ p| ≤ M) →
      ∀ p ∈ D, |partialU D r p|+|partialU D φ p|+
        |partialU D (fun q => Real.log (Ω q)) p| ≤ C := by
  let Ar := 1/2+(|Λ|/2)*M^2*L
  let Aφ := Ar*M/m
  let Aell := (Aφ*M+|Λ| *M/2)*L
  have hAr : 0 ≤ Ar := by dsimp [Ar]; positivity
  have hAφ : 0 ≤ Aφ := by dsimp [Aφ]; positivity
  have hAell : 0 ≤ Aell := by dsimp [Aell]; positivity
  refine ⟨Ar+Aφ+Aell+1,by positivity,?_⟩
  intro X D Ω r φ hsol hcl hRC hnorm hgeom hBNCDR hBNCDZ
  have hshort : ∀ p ∈ D, p.1 ≤ p.2 ∧ p.2-p.1 ≤ L ∧
      ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ D := by
    intro p hp
    have hg := hgeom p hp
    exact ⟨hRC.side hp,by linarith [hg.2.1,hg.2.2.1],
      fun s hs => hg.2.2.2 s ⟨hs.1,hs.2.trans hg.2.1⟩⟩
  have hcentre : ∀ p ∈ D, partialU D r (p.1,p.1) = -1/2 := by
    intro p hp
    have hpp := (hgeom p hp).2.2.2 p.1 ⟨le_rfl,(hgeom p hp).1.le⟩
    have he := BPIds2.gt04_centre_firstOrder hRC hpp
    have hn := hnorm p.1 hpp
    nlinarith [he.1,he.2.1,he.2.2.1]
  have hRbound := bncdU1_radius_bound hsol hcl hM.le hshort hcentre
    (fun p hp => ⟨(hsol.2.2.2.2.2.1 p hp).le,
      (hBNCDZ p hp).2.1,(hBNCDZ p hp).2.2.1,(hBNCDZ p hp).2.2.2.1⟩)
  have hPV : ∀ p ∈ D, |partialV D φ p| ≤ M := by
    intro p hp
    have hb := (hBNCDZ p hp).2.2.2.2
    linarith [abs_nonneg (partialV D r p),
      abs_nonneg (partialV D (fun q => Real.log (Ω q)) p),abs_nonneg (φ p)]
  have hPbound : ∀ p ∈ D, |partialU D φ p| ≤ Aφ := by
    intro p hp
    have hg := hgeom p hp
    have hcen := hg.2.2.2 p.1 ⟨le_rfl,hg.1.le⟩
    exact bncdU1_scalar_ray hsol hcl hg.1 hm hAr hM.le hg.2.2.2
      (hRC.radiusZero p.1 hcen)
      (fun s hs => (hBNCDR _ (hg.2.2.2 s hs)).2.1)
      (fun s hs => hRbound _ (hg.2.2.2 s hs))
      (fun s hs => hPV _ (hg.2.2.2 s hs)) p.2 ⟨hRC.side hp,hg.2.1⟩
  have hLbound := bncdU1_log_lapse_bound hsol hcl hM.le hAφ hRC hnorm hshort
    (fun p hp => ⟨(hsol.2.2.2.2.2.1 p hp).le,(hBNCDZ p hp).2.1,
      hPbound p hp,hPV p hp⟩)
  intro p hp
  have h1 := hRbound p hp
  have h2 := hPbound p hp
  have h3 := hLbound p hp
  change |partialU D r p| ≤ Ar at h1
  change |partialU D (fun q => Real.log (Ω q)) p| ≤ Aell at h3
  linarith

end CriticalCollapse.BnChainB
