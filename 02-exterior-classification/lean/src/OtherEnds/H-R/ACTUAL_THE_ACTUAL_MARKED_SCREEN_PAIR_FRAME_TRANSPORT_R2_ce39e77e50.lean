import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_SCREEN_FRAME_FIBER_WITH_ITS_OWN_PHYSICAL_BASE_AND_TWO_HONEST_TANGENT_PHASES_IS_A_COMPACT_IMAGE_OF_ALL_WRITTEN_FRAMES_R4
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Use the raw observer-unit direction and its actual positive multiple
interchangeably *only* in the screen constraint. Keep both marked vectors
and their original physical base, and use the same smooth timelike covector. -/
theorem ClassificationInput.other_end_actual_full_native_frame_fiber_is_the_real_pair_of_normalized_observer_screen_constraints
    (H:ClassificationInput (M:=M) (S:=S)) (b:M) (k L W:TVec b) (a:ℝ) (ha:a≠0) (hL:L=a • k)
    (e:Fin 2→TVec b) :
    let lam:= -(H.g b W)
    ((∀ i,lam (e i)=0 ∧ H.g b L (e i)=0) ∧ ∀ i j,H.g b (e i) (e j)=if i=j then 1 else 0) ↔
      ((⟨(b,e 0)⟩,⟨(b,e 1)⟩):OriginalHorizonPhase M×OriginalHorizonPhase M)∈H.originalMarkedTwoScreenFiber b k W := by
  dsimp only
  have hPerp (i:Fin 2) : H.g b L (e i)=0 ↔ H.g b k (e i)=0 := by
    have he : H.g b L (e i)=a*H.g b k (e i) := by
      calc
        _ = H.g b (a • k) (e i) := congrArg (fun u:TVec b => H.g b u (e i)) hL
        _ = _ := congrArg (fun d:TVec b→L[ℝ]ℝ => d (e i)) ((H.g b).map_smul a k)
    rw [he,mul_eq_zero]
    exact or_iff_right ha
  have hw (i:Fin 2) : (-(H.g b W)) (e i)=0 ↔ H.g b W (e i)=0 := by
    change -(H.g b W (e i))=0 ↔ H.g b W (e i)=0
    exact neg_eq_zero
  constructor
  · rintro ⟨hs,hg⟩
    refine ⟨rfl,rfl,(hw 0).mp (hs 0).1,(hw 1).mp (hs 1).1,(hPerp 0).mp (hs 0).2,(hPerp 1).mp (hs 1).2,?_,?_,?_⟩
    · simpa using hg 0 0
    · simpa using hg 1 1
    · simpa using hg 0 1
  · rintro ⟨_,_,hW₀,hW₁,hK₀,hK₁,h₀,h₁,h₀₁⟩
    have h₁₀ : H.g b (e 1) (e 0)=0 := ((actualMetric_symmetry H.g H.lorentz b) (e 1) (e 0)).trans h₀₁
    constructor
    · intro i
      fin_cases i
      · exact ⟨(hw 0).mpr hW₀,(hPerp 0).mpr hK₀⟩
      · exact ⟨(hw 1).mpr hW₁,(hPerp 1).mpr hK₁⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · simpa using h₀
      · simpa using h₀₁
      · simpa using h₁₀
      · simpa using h₁

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_full_native_frame_fiber_is_the_real_pair_of_normalized_observer_screen_constraints
