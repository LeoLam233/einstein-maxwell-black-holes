import TOD4_TOD5_S1_ACTUAL_FINITE_CLOSED_SEPARATED_OVERLAPS_USE_ONE_SUPPORTED_TRUE_RADIAL_PROFILE_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_RADIAL_SMOOTHS_WITH_TWO_LOCAL_READS_AGREE_ON_THEIR_COMMON_SOURCE
import TOD4_TOD5_S1_ACTUAL_SEPARATED_ROUGH_VALUE_READS_BOUNDED_LSC_LOCALLY_AND_SAME_RADIAL_MEAN_ON_OVERLAPS
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Set Filter Function Metric Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X ι : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2100000 in
/-- The selected source sheets carry exactly one smoothed scalar over the
whole finite cover. Smoothness is read in every *actual* projection
inverse chart; no global descent of the rough scalar or of the smoothed
one to the ambient spacetime is used. -/
theorem ClassificationInput.actualS1_finite_true_source_radial_means_glue_one_smooth_read
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (π : X→M) (πc : Continuous π) (J : Finset ι)
    (E : ι→OpenPartialHomeomorph X M) (EP : ∀ i∈J,EqOn π (E i) (E i).source)
    (p : ι→M) (R : (i : ι)→ActualS1AuxiliaryBorelRoom H V O (p i)) (U : ι→Set X)
    (Uc : ∀ i∈J,IsCompact (closure (U i)))
    (UR : ∀ i∈J,closure (U i)⊆(E i).source∩π ⁻¹' (R i).ambient)
    (σ : ι→ℝ) (σ0 : ∀ i∈J,0<σ i)
    (Q : Set X) (EQ : ∀ i∈J,(E i).source⊆Q) (h : Q→ℝ) (hs : LowerSemicontinuous h)
    (D : ℝ) (D0 : 0≤D) (bound : ∀ x,0≤h x ∧ h x≤D) :
    ∃ (ψ : ℝ→ℝ) (f : X→ℝ) (a : ι→M→ℝ),
      ContDiff ℝ ∞ ψ ∧ (∀ t,0≤ψ t) ∧ ψ 0=1 ∧
      (∀ (i : ι) (I : i∈J),LowerSemicontinuous (a i) ∧ (∀ y,0≤a i y ∧ a i y≤D) ∧
        ∀ y : (E i).target,a i y.val=h ⟨(E i).symm y.val,EQ i I ((E i).map_target y.property)⟩) ∧
      (∀ i∈J,let g := H.actualS1AuxiliaryWrittenMetric V (p i)
        let ρ := actualS1MetricRadialDensity g ψ
        ContDiffOn ℝ ∞ ρ ((actualS1AuxiliaryNativeTube (p i) O)×ˢuniv) ∧
        ∀ z∈(R i).K,
          (∀ v : SpaceTimeModel,(R i).δ<‖v‖→ρ (z,v)=0) ∧
          (∀ v : SpaceTimeModel,σ i<‖v‖→ρ (z,v)=0) ∧
          (∀ v : SpaceTimeModel,ρ (z,v)≠0→(z,v)∈(R i).A.domain) ∧
          Integrable (fun v=>ρ (z,v)) volume ∧ 0<(R i).mass ψ z) ∧
      (∀ i∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (f∘(E i).symm) ((E i) '' U i)) ∧
      (∀ i∈J,∀ x∈U i,
        let e := extChartAt STModel (p i)
        0<(R i).mass ψ (e (π x)) ∧ f x=(R i).average ψ (a i) (e (π x))/(R i).mass ψ (e (π x))) := by
  classical
  obtain ⟨ψ,ψs,ψ0,ψz,den,sup⟩ := H.actualS1_one_true_radial_profile_fits_all_closed_source_overlaps
    V O Oo KT VS π πc J E EP p R U Uc UR σ σ0
  have each (i : ι) (I : i∈J) :
      ∃ a : M→ℝ,LowerSemicontinuous a ∧ (∀ y,0≤a y ∧ a y≤D) ∧
        ∀ y : (E i).target,a y.val=h ⟨(E i).symm y.val,EQ i I ((E i).map_target y.property)⟩ :=
    actualS1_source_rough_value_admits_bounded_true_lsc_inverse_room_read Q h hs D D0 bound (E i) (EQ i I)
  let a (i : ι) := if I : i∈J then Classical.choose (each i I) else fun _=>0
  have ap (i : ι) (I : i∈J) : LowerSemicontinuous (a i) ∧ (∀ y,0≤a i y ∧ a i y≤D) ∧
      ∀ y : (E i).target,a i y.val=h ⟨(E i).symm y.val,EQ i I ((E i).map_target y.property)⟩ := by
    simpa only [a,dite_eq_left I] using Classical.choose_spec (each i I)
  let e (i : ι) := extChartAt STModel (p i)
  let b (i : ι) (y : M) := (R i).average ψ (a i) (e i y)/(R i).mass ψ (e i y)
  let W : Set X := {x | ∃ i∈J,x∈U i}
  let f (x : X) : ℝ := if X : x∈W then b (Classical.choose X) (π x) else 0
  have up (i : ι) (I : i∈J) {x : X} (X : x∈U i) := UR i I (subset_closure X)
  have read (i : ι) (I : i∈J) (x : X) (X : x∈U i) : f x=b i (π x) := by
    have X' : x∈W := ⟨i,I,X⟩
    rw [show f x=b (Classical.choose X') (π x) by simp only [f,dite_eq_left X']]
    let j : ι := Classical.choose X'
    have J' : j∈J ∧ x∈U j := Classical.choose_spec X'
    exact H.actualS1_same_separated_rough_value_has_one_radial_mean_on_true_overlaps
      V O Oo KT VS (p i) (p j) (R i) (R j) π Q h (E i) (E j)
      (EP i I) (EP j J'.1) (EQ i I) (EQ j J'.1) (a i) (a j) (ap i I).2.2 (ap j J'.1).2.2
      x (up i I X).2 (up j J'.1 J'.2).2 ψ
      (fun z Z=>((den i I).2 z Z).2.2.1) (fun z Z=>((den j J'.1).2 z Z).2.2.1)
      (fun v V'=>by
        have B := sup j J'.1 i I x ⟨subset_closure J'.2,subset_closure X⟩ v V'
        rw [inter_comm] at B
        exact B)
  have positive (i : ι) (I : i∈J) (z : SpaceTimeModel) (Z : z∈(R i).K) :
      0<(R i).mass ψ z := ((den i I).2 z Z).2.2.2.2
  have sm (i : ι) (I : i∈J) : ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (b i) (R i).ambient := by
    have bs : ContDiffOn ℝ ∞ (fun z=>(R i).average ψ (a i) z/(R i).mass ψ z) (R i).U :=
      (R i).normalized_average_of_same_physical_lsc_value_is_smooth ψ (den i I).1
        (fun z Z=>((den i I).2 z Z).1) (positive i I) (a i) (ap i I).1 D D0 (ap i I).2.1
    have bs' : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,ℝ) ∞
        (fun z=>(R i).average ψ (a i) z/(R i).mass ψ z) (R i).U :=
      contMDiffOn_iff_contDiffOn.mpr bs
    have enc : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞
        (e i) (chartAt SpaceTimeModel (p i)).source := contMDiffOn_extChartAt
    have sr : (R i).ambient⊆(chartAt SpaceTimeModel (p i)).source := by
      intro y Y
      have Z : y∈(e i).source := Y.1
      simpa only [e,extChartAt_source] using Z
    exact bs'.comp (enc.mono sr) (fun _ Y=>Y.2)
  refine ⟨ψ,f,a,ψs,ψ0,ψz,ap,den,?_,?_⟩
  · intro i I
    have s : (E i) '' U i⊆(R i).ambient := by
      rintro _ ⟨x,X,rfl⟩
      exact EP i I (up i I X).1 ▸ (up i I X).2
    apply ((sm i I).mono s).congr
    rintro _ ⟨x,X,rfl⟩
    change f ((E i).symm ((E i) x))=b i ((E i) x)
    rw [(E i).left_inv (up i I X).1,←EP i I (up i I X).1]
    exact read i I x X
  · intro i I x X ei
    exact ⟨positive i I _ ((R i).UK (up i I X).2.2),read i I x X⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_finite_true_source_radial_means_glue_one_smooth_read
