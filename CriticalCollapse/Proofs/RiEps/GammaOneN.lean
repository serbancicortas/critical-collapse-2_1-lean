module

public import CriticalCollapse.Proofs.RiEps.Bondi

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-BCU ( §4): the mixed gamma
transport identity and BCL give the missing one-n radial row. This algebra
keeps the common gamma weight X separate from U,V and uses only the
coefficient weights supplied by the preceding source estimates. -/
theorem gammaOneN_second_algebra
    {B U V X P h G Gu S Sv Su Suv : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hX : 0 ≤ X)
    (hP : 1/4 ≤ P) (hh : |h| ≤ B/V)
    (hG : |G| ≤ B*X) (hGu : |Gu| ≤ B*X/U)
    (hS : |S| ≤ B/V) (hSv : |Sv| ≤ B/V^(2 : ℕ))
    (hSu : |Su| ≤ B/(U*V)) (hSuv : |Suv| ≤ B/(U*V^(2 : ℕ))) :
    |Gu*S+G*Su| ≤ 2*B^(2 : ℕ)*X/(U*V) ∧
    |Gu*(Sv+S^(2 : ℕ))+G*(Suv+2*S*Su)| ≤ (2*B^(2 : ℕ)+3*B^(3 : ℕ))*X/(U*V^(2 : ℕ)) ∧
    |(Gu*S+G*Su)/P| ≤ 8*B^(2 : ℕ)*X/(U*V) ∧
    |(Gu*(Sv+S^(2 : ℕ))+G*(Suv+2*S*Su))/P^(2 : ℕ)-h*(Gu*S+G*Su)/P^(3 : ℕ)| ≤
      (32*B^(2 : ℕ)+176*B^(3 : ℕ))*X/(U*V^(2 : ℕ)) := by
  have hs2 : |S|^(2 : ℕ) ≤ (B/V)^(2 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) hS 2
  have hR1 : |Gu*S+G*Su| ≤ 2*B^(2 : ℕ)*X/(U*V) := by
    calc
      _ ≤ |Gu| *|S|+|G| *|Su| := by simpa only [abs_mul] using abs_add_le (Gu*S) (G*Su)
      _ ≤ (B*X/U)*(B/V)+(B*X)*(B/(U*V)) := by gcongr
      _ = _ := by ring
  have hR2 : |Gu*(Sv+S^(2 : ℕ))+G*(Suv+2*S*Su)| ≤ (2*B^(2 : ℕ)+3*B^(3 : ℕ))*X/(U*V^(2 : ℕ)) := by
    calc
      _ ≤ |Gu| *(|Sv|+|S|^(2 : ℕ))+|G| *(|Suv|+2*|S| *|Su|) := by
        calc
          _ ≤ |Gu| *|Sv+S^(2 : ℕ)|+|G| *|Suv+2*S*Su| := by
            simpa only [abs_mul] using abs_add_le (Gu*(Sv+S^(2 : ℕ))) (G*(Suv+2*S*Su))
          _ ≤ _ := by
            gcongr
            · simpa only [abs_pow] using abs_add_le Sv (S^(2 : ℕ))
            · simpa only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using abs_add_le Suv (2*S*Su)
      _ ≤ (B*X/U)*(B/V^(2 : ℕ)+(B/V)^(2 : ℕ))+(B*X)*(B/(U*V^(2 : ℕ))+2*(B/V)*(B/(U*V))) := by gcongr
      _ = _ := by field_simp; ring
  have hC2 : 0 ≤ 2*B^(2 : ℕ)+3*B^(3 : ℕ) := by positivity
  have hBCL := bcl_algebra (a := Gu*S+G*Su)
    (b := Gu*(Sv+S^(2 : ℕ))+G*(Suv+2*S*Su)) (d := 0) (j := 0) (h := h) hP
  refine ⟨hR1,hR2,?_,?_⟩
  · calc
      _ ≤ 4*|Gu*S+G*Su| := hBCL.1
      _ ≤ 4*(2*B^(2 : ℕ)*X/(U*V)) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 16*|Gu*(Sv+S^(2 : ℕ))+G*(Suv+2*S*Su)|+64*|h| *|Gu*S+G*Su| := hBCL.2.1
      _ ≤ 16*((2*B^(2 : ℕ)+3*B^(3 : ℕ))*X/(U*V^(2 : ℕ)))+64*(B/V)*(2*B^(2 : ℕ)*X/(U*V)) := by gcongr
      _ = _ := by field_simp; ring

/-- Graph node RIE-BCU ( §4): the other missing
one-n row, for gammabar=-2r_u, follows from the two mixed radius jets
and the second-order BCL formula. -/
theorem gammaBarOneN_second_algebra {B V X P h R3 R4 : ℝ}
    (hB : 0 ≤ B) (hV : 0 < V) (_hX : 0 ≤ X)
    (hP : 1/4 ≤ P) (hh : |h| ≤ B/V)
    (hR3 : |R3| ≤ B*X) (hR4 : |R4| ≤ B*X/V) :
    |(-2*R4)/P^(2 : ℕ)-h*(-2*R3)/P^(3 : ℕ)| ≤
      (32*B+128*B^(2 : ℕ))*X/V := by
  have hBCL := bcl_algebra (a := -2*R3) (b := -2*R4) (d := 0) (j := 0) (h := h) hP
  calc
    _ ≤ 16*|-2*R4|+64*|h| *|-2*R3| := hBCL.2.1
    _ = 32*|R4|+128*|h| *|R3| := by rw [abs_mul,abs_mul]; norm_num; ring
    _ ≤ 32*(B*X/V)+128*(B/V)*(B*X) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
