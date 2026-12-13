module

public import CriticalCollapse.Proofs.BnChainD.MovingBulkEquations
public import CriticalCollapse.Proofs.BnChainD.MovingBulkRows
public import CriticalCollapse.Proofs.Cext206.MixedGeometry

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GtCt14 GGGou2

private theorem closed_bulk_geometry {a c X δ : ℝ} (ha : a < c) (hδ : 0 < δ)
    (hX : c + δ ≤ X) :
    let S := bnc04Domain a c X ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
    Convex ℝ S ∧ UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) := by
  intro S
  let gap : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  have hconv : Convex ℝ S :=
    (Cext206.bn17_convex _ _ _).inter ((convex_Ici δ).linear_preimage gap)
  let O := (Prod.fst ⁻¹' Ioo a c ∩ (fun p : ℝ × ℝ => p.2-p.1) ⁻¹' Ioi δ) ∩
    Prod.snd ⁻¹' Iio X
  have ho : IsOpen O := ((isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioi.preimage (continuous_snd.sub continuous_fst))).inter
    (isOpen_Iio.preimage continuous_snd)
  have hsub : O ⊆ S := by
    intro p hp
    change ((a < p.1 ∧ p.1 < c) ∧ δ < p.2-p.1) ∧ p.2 < X at hp
    exact ⟨⟨hp.1.1.1.le,hp.1.1.2.le,by linarith [hp.1.2],hp.2.le⟩,hp.1.2.le⟩
  have hne : (interior S).Nonempty := by
    refine ⟨((a+c)/2,(a+3*c)/4+δ),interior_maximal hsub ho ?_⟩
    change ((a < (a+c)/2 ∧ (a+c)/2 < c) ∧ δ < (a+3*c)/4+δ-(a+c)/2) ∧
      (a+3*c)/4+δ < X
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  refine ⟨hconv,uniqueDiffOn_convex hconv hne,?_⟩
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure

/-- Graph node BNC09-07. The two transported
second jets have a common modulus on the whole closed moving bulk.
The characteristic lengths and all derivative carriers move. A
uniform upper bound on the span suffices for this analytic step. -/
theorem bnc0907_closed_bulk_transport_of_second_bounds
    {a δ T m ρ C Λ : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hρ : 0 < ρ) (hC : 0 ≤ C)
    {c X : ℕ → ℝ} {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (ha : ∀ n, a < c n) (hwidth : ∀ n, c n+δ ≤ X n) (hspan : ∀ n, X n-a ≤ T) :
    let D := fun n => bnc04Domain a (c n) (X n)
    let S := fun n => D n ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
    let y := fun n => partialU (D n) (partialU (D n) (φ n))
    let w := fun n => partialU (D n) (partialU (D n) (fun p => Real.log (Ω n p)))
    (∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n)) →
    (∀ n p, p ∈ S n → m ≤ Ω n p ∧ ρ ≤ r n p) →
    (∀ n, JetDist 2 (S n) (Ω n) (fun _ => 0) C ∧
      JetDist 2 (S n) (r n) (fun _ => 0) C ∧ JetDist 2 (S n) (φ n) (fun _ => 0) C) →
    (∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ u ∈ Icc a (c n), ∀ z ∈ Icc a (c n),
      |u-z| < d → |y n (u,u+δ)-y n (z,z+δ)| ≤ ε ∧
        |w n (u,u+δ)-w n (z,z+δ)| ≤ ε) →
    ∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ p ∈ S n, ∀ q ∈ S n, dist p q < d →
      |y n p-y n q| < ε ∧ |w n p-w n q| < ε := by
  intro D S y w hs hlower hbounds hinit
  have hgeom n := closed_bulk_geometry (ha n) hδ (hwidth n)
  have hsub (n) : S n ⊆ D n := inter_subset_left
  have hres n := Model2.isDoubleNullSolution_mono (hs n) (hsub n) (hgeom n).2.1
  have cr n : ContDiffOn ℝ 3 (r n) (D n) := (hs n).2.2.2.1.of_le (by norm_num)
  have cw n : ContDiffOn ℝ 3 (fun p => Real.log (Ω n p)) (D n) :=
    (hs n).2.2.1.log (fun p hp => ((hs n).2.2.2.2.2.1 p hp).ne')
  have transfer {n : ℕ} {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 3 f (D n))
      (word : List Bool) (hword : word.length ≤ 3) :
      EqOn (wordPartial (S n) word f) (wordPartial (D n) word f) (S n) :=
    GtCore148.gt22_words_subset (hsub n) (hgeom n).2.1 (hs n).2.1 word
      (cf.of_le (by exact_mod_cast hword))
  obtain ⟨B,hCB,hrows⟩ := bnc0907_bulk_constraint_rows (Λ := Λ) hm hρ hC
  have hB := hC.trans hCB
  have hΩ n := (hbounds n).1
  have hr n := (hbounds n).2.1
  have hφ n := (hbounds n).2.2
  have rows n := hrows (S n) (Ω n) (r n) (φ n) (hres n) (hgeom n).2.2
    (fun p hp => (hlower n p hp).1) (fun p hp => (hlower n p hp).2) (hΩ n) (hr n) (hφ n)
  have third (n) (p) (hp : p ∈ S n) :
      |partialU (S n) (partialU (S n) (partialU (S n) (r n))) p| ≤ B ∧
      |partialU (S n) (partialV (S n) (partialV (S n) (r n))) p| ≤ B ∧
      |partialU (S n) (partialV (S n) (partialV (S n) (φ n))) p| ≤ B := by
    refine ⟨GtCore148.gt22_words_of_jetDist [true,true,true] (rows n).2.1 (by decide) p hp,
      GtCore148.gt22_words_of_jetDist [true,false,false] (rows n).2.1 (by decide) p hp,?_⟩
    have hmix := GtCore148.gt22_words_of_jetDist [false] (rows n).2.2 (by decide) p hp
    have he := wordPartial_eq_canonical (hgeom n).2.1 (hgeom n).2.2 [false,true,false]
      (hres n).2.2.2.2.1 (by simp) hp
    change |partialV (S n) (partialU (S n) (partialV (S n) (φ n))) p| ≤ B at hmix
    have he' : partialV (S n) (partialU (S n) (partialV (S n) (φ n))) p =
        partialU (S n) (partialV (S n) (partialV (S n) (φ n))) p := by
      simpa [wordPartial,Function.iterate_succ_apply] using he
    rwa [← he']
  let K := 1+B+3*B^2/ρ+|Λ| * B^2
  have lower n := bnc0907_actual_lower_first_jets hB hρ (hres n) (hgeom n).2.2
    (fun p hp => (hlower n p hp).2) ((hΩ n).mono hCB) ((hr n).mono hCB)
    ((hφ n).mono hCB) (third n)
  have hK : 0 ≤ K := (lower 0).1.le
  have vector n := bnc0907_lower_vector_bounds (hgeom n).1 hK
    (fun i => ((lower n).2 i).1) (fun i => ((lower n).2 i).2)
  have hv (n) (p : ℝ × ℝ) (hp : p ∈ S n) :
      bnc0907LowerJet (S n) (Ω n) (r n) (φ n) p =
        bnc0907LowerJet (D n) (Ω n) (r n) (φ n) p := by
    have e (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f (D n)) :
        partialU (S n) f p = partialU (D n) f p ∧
        partialV (S n) f p = partialV (D n) f p ∧
        partialU (S n) (partialU (S n) f) p = partialU (D n) (partialU (D n) f) p ∧
        partialU (S n) (partialV (S n) f) p = partialU (D n) (partialV (D n) f) p :=
      ⟨transfer hf [true] (by decide) hp,transfer hf [false] (by decide) hp,
        transfer hf [true,true] (by decide) hp,transfer hf [true,false] (by decide) hp⟩
    obtain ⟨rU,rV,rUU,rUV⟩ := e _ (cr n)
    obtain ⟨pU,pV,_,pUV⟩ := e _ (hs n).2.2.2.2.1
    have oU := (e _ (hs n).2.2.1).1
    simp only [bnc0907LowerJet,rU,rV,rUU,rUV,pU,pV,pUV,oU]
  let U := fun n => Icc a (c n)
  let H := fun n u => X n-u-δ
  let shift := fun (p : ℝ × ℝ) => (p.1,p.2-p.1-δ)
  let lift := fun (p : ℝ × ℝ) => (p.1,p.1+δ+p.2)
  have hmem (n) (p : ℝ × ℝ) (hu : p.1 ∈ U n) (ht : p.2 ∈ Icc 0 (H n p.1)) :
      lift p ∈ S n :=
    ⟨⟨hu.1,hu.2,by dsimp [lift]; linarith [ht.1],by dsimp [lift]; linarith [ht.2]⟩,
      by dsimp [lift]; linarith [ht.1]⟩
  have hDist (p q : ℝ × ℝ) : dist (shift p) (shift q) ≤ 2*dist p q := by
    have h₁ := le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have h₂ := le_max_right (dist p.1 q.1) (dist p.2 q.2)
    rw [← Prod.dist_eq,Real.dist_eq] at h₁ h₂
    rw [Prod.dist_eq,max_le_iff]
    change dist p.1 q.1 ≤ 2*dist p q ∧ dist (p.2-p.1-δ) (q.2-q.1-δ) ≤ 2*dist p q
    rw [Real.dist_eq,Real.dist_eq,
      show p.2-p.1-δ-(q.2-q.1-δ) = (p.2-q.2)-(p.1-q.1) by ring]
    exact ⟨by linarith [dist_nonneg (x := p) (y := q)],(abs_sub _ _).trans (by linarith)⟩
  have transport := bnc0907_actual_transport_moving_lengths (δ := δ) (U := U) (H := H) (T := T)
    hρ hK (show 0 ≤ 4*K by positivity) hB hs
    (fun n => Cext206.bn17_mem_closure_interior (ha n) (by linarith [hwidth n]))
    (fun n u hu => by dsimp [H]; linarith [hu.1,hspan n])
    (fun n u hu t ht => (hmem n (u,t) hu ht).1)
    (by
      intro n p hp
      have hx := hmem n p hp.1 hp.2
      change ‖bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (lift p)‖ ≤ K ∧ ρ ≤ r n (lift p)
      rw [← hv n _ hx]
      exact ⟨(vector n).1 _ hx,(hlower n _ hx).2⟩)
    (by
      intro n p q hp hq
      have hp' := hmem n p hp.1 hp.2
      have hq' := hmem n q hq.1 hq.2
      change dist (bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (lift p))
        (bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (lift q)) ≤ 4*K*dist p q
      rw [← hv n _ hp',← hv n _ hq']
      exact ((vector n).2 _ hp' _ hq').trans
        ((mul_le_mul_of_nonneg_left (bnc0907_shifted_strip_dist δ p q) (by positivity)).trans_eq (by ring)))
    (by
      intro n p hp
      have hx := hmem n p hp.1 hp.2
      change |y n (lift p)| ≤ B ∧ |w n (lift p)| ≤ B
      change |wordPartial (D n) [true,true] (φ n) (lift p)| ≤ B ∧
        |wordPartial (D n) [true,true] (fun p => Real.log (Ω n p)) (lift p)| ≤ B
      rw [← transfer (hs n).2.2.2.2.1 [true,true] (by decide) hx,
        ← transfer (cw n) [true,true] (by decide) hx]
      exact ⟨GtCore148.gt22_words_of_jetDist _ ((hφ n).mono hCB) (by decide) _ hx,
        GtCore148.gt22_words_of_jetDist _ (rows n).1 (by decide) _ hx⟩)
    (by simpa only [U,y,w,add_zero] using hinit)
  intro ε hε
  obtain ⟨d,hd,h⟩ := transport ε hε
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [h] with n hn p hp q hq hpq
  have mem (z : ℝ × ℝ) (hz : z ∈ S n) :
      (shift z).1 ∈ U n ∧ (shift z).2 ∈ Icc 0 (H n (shift z).1) :=
    ⟨⟨hz.1.1,hz.1.2.1⟩,by
      have hg : δ ≤ z.2-z.1 := hz.2
      exact sub_nonneg.mpr hg,
      by dsimp [shift,H]; linarith [hz.1.2.2.2]⟩
  have cancel (z : ℝ × ℝ) : lift (shift z) = z := Prod.ext rfl (by dsimp [lift,shift]; ring)
  have hh := hn (shift p) (mem p hp) (shift q) (mem q hq)
    ((hDist p q).trans_lt (by linarith))
  change |y n (lift (shift p))-y n (lift (shift q))| < ε ∧
    |w n (lift (shift p))-w n (lift (shift q))| < ε at hh
  simpa only [cancel] using hh

end CriticalCollapse.BnChainD
