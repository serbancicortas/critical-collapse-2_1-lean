module

public import CriticalCollapse.Proofs.C3Fwd.ActualForcingJetErrors
public import CriticalCollapse.Proofs.C3Fwd.ScalarNextError
public import CriticalCollapse.Proofs.C3Fwd.WaveNextError
public import CriticalCollapse.Proofs.C3Fwd.RayJetDifferences

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 GtCore148 Gt36Q.Gluing Ode4

/-- Graph node P53G-CONV, complete total-order induction step
(P52-GAPS L260–266): the preceding full scalar/log/radius errors and
known pure-V errors give the NEXT full (n+1,n+1,n+2) error. The scalar
top jet is obtained by its affine Volterra equation, logarithmic lapse
by its wave equation, and radius by both constraints. Constants precede
the approximation and error factor. -/
theorem p53gConv_total_order_step (n : ℕ) (Λ r₀ C : ℝ)
    (hn : 1 ≤ n) (hr₀ : 0 < r₀) (hC : 1 ≤ C) :
    ∃ K ≥ 1, ∀ (k : ℕ) (a b T : ℝ), a < b → 0 < T → T ≤ 1 → n+1 ≤ k →
    ∀ Ω r φ Ω₀ s ψ : ℝ × ℝ → ℝ,
    let D := Icc a b ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ → IsDoubleNullSolution k Λ D Ω₀ s ψ →
    (∀ p ∈ D, r₀ ≤ r p) → (∀ p ∈ D, r₀ ≤ s p) →
    (∀ u ∈ Icc a b, Ω (u,0)=Ω₀ (u,0) ∧ φ (u,0)=ψ (u,0)) →
    JetDist (n+1) D r (fun _ => 0) C → JetDist (n+1) D s (fun _ => 0) C →
    JetDist n D φ (fun _ => 0) C → JetDist (n+1) D ψ (fun _ => 0) C →
    JetDist n D (fun p => Real.log (Ω p)) (fun _ => 0) C →
    JetDist (n+1) D (fun p => Real.log (Ω₀ p)) (fun _ => 0) C →
    JetDist n D (bn08PhiSource D s ψ) (fun _ => 0) C →
    ∀ ρ ∈ Icc 0 1,
    JetDist (n+1) D r s (C*ρ) → JetDist n D φ ψ (C*ρ) →
    JetDist n D (fun p => Real.log (Ω p)) (fun p => Real.log (Ω₀ p)) (C*ρ) →
    (∀ p ∈ D, |((partialV D)^[n+1] φ) p-((partialV D)^[n+1] ψ) p| ≤ C*ρ ∧
      |((partialV D)^[n+1] (fun q => Real.log (Ω q))) p-
        ((partialV D)^[n+1] (fun q => Real.log (Ω₀ q))) p| ≤ C*ρ) →
    JetDist (n+1) D φ ψ (K*ρ) ∧
    JetDist (n+1) D (fun p => Real.log (Ω p)) (fun p => Real.log (Ω₀ p)) (K*ρ) ∧
    JetDist (n+2) D r s (K*ρ) := by
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨L,hL,hlow⟩ := p53gConv_actual_forcing_jet_difference (n-1) Λ r₀ C hr₀ hC0
  let Cs := 1+C+L
  have hCs : 0 ≤ Cs := by dsimp [Cs]; positivity
  have hCCs : C ≤ Cs := by dsimp [Cs]; linarith
  have hLCs : L ≤ Cs := by dsimp [Cs]; linarith
  obtain ⟨P,hP,hscalar⟩ := p53gConv_scalar_next_error n r₀ Cs hn hr₀ hCs
  let Cp := 1+C+P
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  have hCCp : C ≤ Cp := by dsimp [Cp]; linarith
  have hPCp : P ≤ Cp := by dsimp [Cp]; linarith
  obtain ⟨F,hF,hfull⟩ := p53gConv_actual_forcing_jet_difference n Λ r₀ Cp hr₀ hCp
  let Cl := 1+C+F
  let W := Cl+Cl*Real.exp Cl
  have hCl : 0 ≤ Cl := by dsimp [Cl]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hCCl : C ≤ Cl := by dsimp [Cl]; linarith
  have hFCl : F ≤ Cl := by dsimp [Cl]; linarith
  let Cr := 1+C+P+W
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hCCr : C ≤ Cr := by dsimp [Cr]; linarith
  have hPCr : P ≤ Cr := by dsimp [Cr]; linarith
  have hWCr : W ≤ Cr := by dsimp [Cr]; linarith
  obtain ⟨R,hR,hray⟩ := p53gConv_ray_jet_difference n Cr hCr
  let Br := 1+C+F+R
  let K := 1+P+W+Br
  have hBr : 0 ≤ Br := by dsimp [Br]; positivity
  have hCBr : C ≤ Br := by dsimp [Br]; linarith
  have hFBr : F ≤ Br := by dsimp [Br]; linarith
  have hRBr : R ≤ Br := by dsimp [Br]; linarith
  have hPK : P ≤ K := by dsimp [K]; linarith
  have hWK : W ≤ K := by dsimp [K]; linarith
  have hBrK : Br ≤ K := by dsimp [K]; linarith
  refine ⟨K,by dsimp [K,Br]; linarith,?_⟩
  intro k a b T hab hT hT1 hnk Ω r φ Ω₀ s ψ D hs ht hrad hsrad hedge br bs bp bq bl bm bF ρ hρ dr dp dl hnormal
  have widen {j : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
      (h : JetDist j D f g (A*ρ)) (hAB : A ≤ B) : JetDist j D f g (B*ρ) :=
    h.mono (mul_le_mul_of_nonneg_right hAB hρ.1)
  have lowBound {j m : ℕ} {f : ℝ × ℝ → ℝ} (hjm : j ≤ m)
      (h : JetDist m D f (fun _ => 0) C) := p53gConv_jet_order_le hjm h
  have lowError {j m : ℕ} {f g : ℝ × ℝ → ℝ} (hjm : j ≤ m)
      (h : JetDist m D f g (C*ρ)) := p53gConv_jet_order_le hjm h
  have hlowF := hlow hs ht (by omega)
    (lowBound (by omega) br) (lowBound (by omega) bs)
    (lowBound (by omega) bl) (lowBound (by omega) bm)
    (lowBound (by omega) bp) (lowBound (by omega) bq) hrad hsrad ρ hρ.1
    (lowError (by omega) dr) (lowError (by omega) dl) (lowError (by omega) dp)
  have hp := hscalar k Λ a b T hab hT hT1 hnk Ω r φ Ω₀ s ψ hs ht hrad hsrad
    (fun u hu => (hedge u hu).2)
    (br.mono hCCs) (bs.mono hCCs) (bp.mono hCCs) (bq.mono hCCs) (bF.mono hCCs)
    ρ hρ (widen dr hCCs) (widen dp hCCs) (widen hlowF.1 hLCs)
    (fun p hp => (hnormal p hp).1.trans (mul_le_mul_of_nonneg_right hCCs hρ.1))
  have bpNext : JetDist (n+1) D φ (fun _ => 0) Cp := by
    have hh := hp.trans bq
    exact hh.mono (by dsimp [Cp]; nlinarith only [mul_le_mul_of_nonneg_left hρ.2 hP])
  have hfullF := hfull hs ht hnk (br.mono hCCp) (bs.mono hCCp)
    (bl.mono hCCp) ((lowBound (by omega) bm).mono hCCp)
    bpNext (bq.mono hCCp) hrad hsrad ρ hρ.1
    (widen dr hCCp) (widen dl hCCp) (widen hp hPCp)
  have hD := hs.2.1
  have hcl : D ⊆ closure (interior D) :=
    Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
      ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hpos : ∀ p ∈ D, 0 < r p := fun p hp => hr₀.trans_le (hrad p hp)
  have hspos : ∀ p ∈ D, 0 < s p := fun p hp => hr₀.trans_le (hsrad p hp)
  have hsrc := gt20_sources hs hpos
  have href := gt20_sources ht hspos
  have cr : ContDiffOn ℝ (n+1:ℕ) r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have cs : ContDiffOn ℝ (n+1:ℕ) s D := ht.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have cp : ContDiffOn ℝ (n+1:ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cq : ContDiffOn ℝ (n+1:ℕ) ψ D := ht.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cl : ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ω p)) D :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hnk)
  have cm : ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ω₀ p)) D :=
    (ht.2.2.1.log (fun p hp => (ht.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hnk)
  have cLF : ContDiffOn ℝ n (bn08LogSource Λ D Ω φ) D := hsrc.2.1.of_le
    (by exact_mod_cast (show n ≤ k-1 by omega))
  have cLG : ContDiffOn ℝ n (bn08LogSource Λ D Ω₀ ψ) D := href.2.1.of_le
    (by exact_mod_cast (show n ≤ k-1 by omega))
  have hw := p53gConv_wave_next_error hn hab hT hT1 hCl hρ.1 cl cm cLF cLG
    hsrc.2.2.2.2.1 href.2.2.2.2.1
    (fun u hu => congrArg Real.log (hedge u hu).1)
    (widen dl hCCl) (widen hfullF.2.1 hFCl)
    (fun p hp => (hnormal p hp).2.trans (mul_le_mul_of_nonneg_right hCCl hρ.1))
  have bwNext : JetDist (n+1) D (fun p => Real.log (Ω p)) (fun _ => 0) Cr := by
    have hh : JetDist (n+1) D (fun p => Real.log (Ω p)) (fun _ => 0) (W*ρ+C) := hw.trans bm
    exact hh.mono (by dsimp [Cr]; nlinarith only [hP,mul_le_mul_of_nonneg_left hρ.2 hW])
  have hrayF := hray hs ht cr cs cl cm cp cq (br.mono hCCr) (bs.mono hCCr)
    bwNext (bm.mono hCCr)
    (bpNext.mono (by dsimp [Cp,Cr]; linarith)) (bq.mono hCCr)
    ρ hρ.1 (widen dr hCCr) (widen hw hWCr) (widen hp hPCr)
  have cRF : ContDiffOn ℝ n (bn08RadiusSource Λ Ω r) D := hsrc.2.2.1.of_le
    (by exact_mod_cast (show n ≤ k by omega))
  have cRG : ContDiffOn ℝ n (bn08RadiusSource Λ Ω₀ s) D := href.2.2.1.of_le
    (by exact_mod_cast (show n ≤ k by omega))
  have hr := p53gConv_radius_next_error hD hcl
    (hs.2.2.2.1.of_le (by exact_mod_cast (show n+2 ≤ k+1 by omega)))
    (ht.2.2.2.1.of_le (by exact_mod_cast (show n+2 ≤ k+1 by omega)))
    cRF cRG hsrc.2.2.2.2.2 href.2.2.2.2.2
    (widen dr hCBr) (widen hfullF.2.2 hFBr) (widen hrayF.1 hRBr) (widen hrayF.2 hRBr)
  exact ⟨widen hp hPK,widen hw hWK,widen hr hBrK⟩

end CriticalCollapse.C3Fwd
