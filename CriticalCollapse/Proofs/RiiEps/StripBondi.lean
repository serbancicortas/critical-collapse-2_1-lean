module

public import CriticalCollapse.Proofs.RiiEps.StripCharts
public import CriticalCollapse.Proofs.RiiEps.StripGeometry
public import CriticalCollapse.Proofs.RiiEps.BondiBounds

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2

/-- Graph node RIIE2-M (source L.2723–2728), actual-strip analytic helper.
Constructs all Bondi fields and their domains from the solution; consumes
the listed pointwise projections of G/Z0. The bound is chosen before every
strip, field and point. The full predecessor adapter is stated separately. -/
theorem strip_bondi_estimates {C L : ℝ} (hC : 1 ≤ C) :
    ∃ K > 0, ∀ (n uIn uEnd wEnd : ℝ) (Omega2 r phi : ℝ × ℝ → ℝ),
      4 ≤ n → uIn < uEnd → uEnd < 0 → -1 ≤ wEnd → wEnd < 0 →
      |uIn| ≤ 1 → C*|uIn| ≤ (1/8 : ℝ) →
      IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi →
      (∀ p ∈ strip uIn uEnd wEnd,
        (|p.1|^(3-1/(2*n))+|p.2|^(2*n-1))/C ≤
          partialV (strip uIn uEnd wEnd) r p ∧
        |bondiGamma (strip uIn uEnd wEnd) Omega2 r p| ≤
          C*|p.1|^(1-1/(2*n))/(|p.1|^(3-1/(2*n))+|p.2|^(2*n-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun w => phi (p.1,w)) (Icc wEnd 0) p.2| ≤
            C*stripScalarWeight n |p.1| |p.2| j) ∧
        (∀ j : ℕ, 2 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun w => r (p.1,w)) (Icc wEnd 0) p.2| ≤
            C*stripRadiusWeight n |p.1| |p.2| j) ∧
        |partialU (strip uIn uEnd wEnd) phi p| ≤ C*|p.1|^(-(1 : ℝ))) →
      (∀ p ∈ strip uIn uEnd wEnd,
        |r p-|p.1|/2| ≤ C*|p.1|^(3-1/(2*n)) ∧
        |partialU (strip uIn uEnd wEnd) r p+1/2| ≤ C*|p.1|^(2-1/(2*n))) →
      let D := strip uIn uEnd wEnd
      let inv := Function.invFunOn (bondiMap r) D
      let Phi := phi ∘ inv
      let gamma := bondiGamma D Omega2 r ∘ inv
      let bar := bondiGammabar D r ∘ inv
      let N := partialU D phi ∘ inv
      ∀ p ∈ D, let J := fixedUSlice (bondiMap r '' D) p.1
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => gamma (p.1,rho)) J (r p)| ≤
            K*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => bar (p.1,rho)) J (r p)| ≤
            K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        |bar (p.1,r p)| ≤ K ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => Phi (p.1,rho)) J (r p)| ≤
            K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => N (p.1,rho)) J (r p)| ≤
            K*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        |N (p.1,r p)| ≤ K*|p.1|^(-(1 : ℝ)) := by
  have h8 : 1 ≤ 8*C := by linarith
  obtain ⟨K,hK,hbound⟩ := riiE2M_of_inputs (L := L) h8
  refine ⟨K,hK,?_⟩
  intro n uIn uEnd wEnd Omega2 r phi hn hu huEnd hw1 hw hu1 hsmall hsol hrows hzero
  let D := strip uIn uEnd wEnd
  have hU (p : ℝ × ℝ) (hp : p ∈ D) :
      0 < |p.1| ∧ |p.1| ≤ 1 ∧ C*|p.1| ≤ (1/8 : ℝ) := by
    have hpneg : p.1 < 0 := hp.1.2.trans_lt huEnd
    have hInneg : uIn < 0 := hu.trans huEnd
    have hle : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hpneg,abs_of_neg hInneg]
      linarith [hp.1.1]
    exact ⟨abs_pos.mpr hpneg.ne,hle.trans hu1,
      (mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ C)).trans hsmall⟩
  have hv : ∀ p ∈ D, 0 < partialV D r p := by
    intro p hp
    have hpU := (hU p hp).1
    exact (div_pos (by positivity : 0 < |p.1|^(3-1/(2*n))+|p.2|^(2*n-1))
      (by linarith : 0 < C)).trans_le (hrows p hp).1
  have hsizes (p : ℝ × ℝ) (hp : p ∈ D) :
      |p.1|/(8*C) ≤ r p ∧ |r p| ≤ (8*C)*|p.1| ∧
      |bondiGamma D Omega2 r p| ≤ (8*C)*|p.1|^(-(2 : ℝ)) ∧
      |bondiGammabar D r p| ≤ 8*C ∧
      |partialU D phi p| ≤ (8*C)*|p.1|^(-(1 : ℝ)) := by
    have hh := hU p hp
    exact strip_bondi_sizes hn hh.1 hh.2.1 hC hh.2.2 (hzero p hp).1 (hzero p hp).2
      (strip_gamma_size hh.1 (abs_nonneg _) (by linarith) (hrows p hp).2.1)
      (hrows p hp).2.2.2.2
  have hrpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < r p :=
    (div_pos (hU p hp).1 (by linarith : 0 < 8*C)).trans_le (hsizes p hp).1
  obtain ⟨hPhi,hgamma,hbar,hN,hPhiEq,hgammaEq,hbarEq,hNEq⟩ := strip_bondi_fields hsol hv
  have hclosed : D ⊆ closure (interior D) := by
    have he : closure (interior D) = D := by
      dsimp only [D,strip]
      rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hu.ne,
        closure_interior_Icc hw.ne]
    rw [he]
  dsimp only
  intro p hp
  let I := Icc wEnd 0
  let J := fixedUSlice (bondiMap r '' D) p.1
  let inv := Function.invFunOn (bondiMap r) D
  let f := fun rho => phi (inv (p.1,rho))
  let g := fun rho => bondiGamma D Omega2 r (inv (p.1,rho))
  let b := fun rho => bondiGammabar D r (inv (p.1,rho))
  let N := fun rho => partialU D phi (inv (p.1,rho))
  let R := fun w => r (p.1,w)
  obtain ⟨hJeq,hJends⟩ := strip_bondi_slice hw hp.1 hsol hv
  have hJ : UniqueDiffOn ℝ J := by
    dsimp only [J,D]
    rw [hJeq]
    exact uniqueDiffOn_Icc hJends
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hw
  have hmap : MapsTo R I J := fun w hwI => ⟨(p.1,w),⟨hp.1,hwI⟩,rfl⟩
  have hx0 : ∀ x ∈ J, x ≠ 0 := by
    rintro x ⟨q,hq,heq⟩
    have hx := congrArg Prod.snd heq
    change r q = x at hx
    rw [← hx]
    exact (hrpos q hq).ne'
  have hpath : ContDiff ℝ 3 (fun rho : ℝ => (p.1,rho)) := contDiff_const.prodMk contDiff_id
  have hf : ContDiffOn ℝ 3 f J := hPhi.comp hpath.contDiffOn (fun _ hx => hx)
  have hr : ContDiffOn ℝ 3 R I :=
    (hsol.2.2.2.1.of_le (by norm_num)).comp hpath.contDiffOn (fun _ hwI => ⟨hp.1,hwI⟩)
  have heq : EqOn (f ∘ R) (fun w => phi (p.1,w)) I := by
    intro w hwI
    exact hPhiEq (x := (p.1,w)) ⟨hp.1,hwI⟩
  have hrv : derivWithin R I p.2 = partialV D r p := by
    have he := (fixed_slice_hasDeriv (hsol.2.2.2.1.differentiableOn (by norm_num) p hp)).mono
      (show I ⊆ fixedUSlice D p.1 from fun w hwI => ⟨hp.1,hwI⟩)
    exact he.derivWithin (hI p.2 hp.2)
  have heqs := model_bondi_radial_identities hsol hclosed hv hPhiEq hgammaEq hbarEq hNEq
    (hPhi.differentiableOn (by norm_num)) (hgamma.differentiableOn (by norm_num))
    (hbar.differentiableOn (by norm_num)) (hN.differentiableOn (by norm_num)) hJ
  have hcoeff : C ≤ 8*C := by linarith
  have hs (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) :
      |iteratedDerivWithin j (f ∘ R) I p.2| ≤ (8*C)*stripScalarWeight n |p.1| |p.2| j := by
    rw [iteratedDerivWithin_congr heq hp.2]
    exact ((hrows p hp).2.2.1 j hj hj3).trans
      (mul_le_mul_of_nonneg_right hcoeff (by dsimp [stripScalarWeight]; split_ifs <;> positivity))
  have hz (j : ℕ) (hj : 2 ≤ j) (hj3 : j ≤ 3) :
      |iteratedDerivWithin j R I p.2| ≤ (8*C)*stripRadiusWeight n |p.1| |p.2| j :=
    ((hrows p hp).2.2.2.1 j hj hj3).trans
      (mul_le_mul_of_nonneg_right hcoeff (by dsimp [stripRadiusWeight]; positivity))
  have hrvbound : (|p.1|^(3-1/(2*n))+|p.2|^(2*n-1))/(8*C) ≤ derivWithin R I p.2 := by
    rw [hrv]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith : 0 < C) hcoeff).trans
      (hrows p hp).1
  have hgsize : |g (R p.2)| ≤ (8*C)*|p.1|^(-(2 : ℝ)) := by
    have he : g (R p.2) = bondiGamma D Omega2 r p := hgammaEq hp
    rw [he]
    exact (hsizes p hp).2.2.1
  have hbsize : |b (R p.2)| ≤ 8*C := by
    have he : b (R p.2) = bondiGammabar D r p := hbarEq hp
    rw [he]
    exact (hsizes p hp).2.2.2.1
  have hnsize : |N (R p.2)| ≤ (8*C)*|p.1|^(-(1 : ℝ)) := by
    have he : N (R p.2) = partialU D phi p := hNEq hp
    rw [he]
    exact (hsizes p hp).2.2.2.2
  apply hbound n |p.1| |p.2| I J f g b N R p.2 hn (hU p hp).1 (hU p hp).2.1
    (abs_nonneg _) (by rw [abs_of_nonpos hp.2.2]; linarith [hp.2.1]) hI hJ hp.2 hmap hx0
    ⟨hf,hr,hrvbound,by simpa only [iteratedDerivWithin_one] using hs 1 (by omega) (by omega),
      hs 2 (by omega) (by omega),hs 3 (by omega) (by omega),
      hz 2 (by omega) (by omega),hz 3 (by omega) (by omega)⟩
    ⟨(hsizes p hp).1,(hsizes p hp).2.1,hgsize,hbsize,hnsize⟩
  · intro x hx
    exact (heqs x hx (hx0 x hx)).1
  · intro x hx
    exact (heqs x hx (hx0 x hx)).2.1
  · intro x hx
    exact (heqs x hx (hx0 x hx)).2.2

end CriticalCollapse.RiiEps
