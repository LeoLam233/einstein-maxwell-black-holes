import TOD4_TOD5_S1_ACTUAL_TRUE_LOCAL_SEPARATED_INVERSE_CHART_PRODUCES_ITS_OWN_NORMALIZED_VERTICAL_MOTION_WITH_ORIGINAL_PHYSICAL_VELOCITY_R2
import TOD4_TOD5_S1_ACTUAL_ACTUAL_NATIVE_INVERTIBLE_JET_OF_THE_THICKENED_PROJECTION_PAYS_A_REAL_PHYSICAL_LOCAL_INVERSE
import TOD4_S1_ACTUAL_AUXILIARY_METRIC_NATIVE_CONNECTION_AND_RECHART_R2
import TOD4_TOD5_S1_ACTUAL_EVERY_SIGNED_SHORT_VERTICAL_SUBSEGMENT_IS_A_TRUE_ORIGINAL_CHRONOLOGICAL_MOVE_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- The same physical future observer and the first genuine
temporal function give a labelled vertical in every actual open
inverse room. It has exactly the original clock and the original
written velocity. In particular the two native elapsed-time
directions give opposite chronological comparisons in the
original ambient spacetime. -/
theorem ClassificationInput.actualS1_true_original_temporal_window_constructs_its_own_physical_vertical
    (H : ClassificationInput (M:=M) (S:=S))
    (π : X→M) (τ : X→ℝ) (V : (y : M)→TVec y)
    (A : OpenPartialHomeomorph X M) (p : M) (U : Set X)
    (Uo : IsOpen U) (US : U⊆A.source) (read : EqOn π A A.source)
    (src : MapsTo π U (extChartAt STModel p).source)
    (τS : ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘A.symm) (A '' U))
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (fut : ∀ x∈U,FutureTimelike H.g H.timeDirection (π x) (V (π x)))
    (x₀ : X) (X₀ : x₀∈U) :
    let e := extChartAt STModel p
    let g := coordTensor H.g p
    let a := H.actualS1AuxiliaryWrittenMetric V p
    let Vp := writtenTime V p
    let k := fun z=>(fderiv ℝ (τ∘A.symm∘e.symm) z (Vp z))⁻¹
    (∀ x∈U,∀ u : SpaceTimeModel,chartB a (e (π x)) u u=1 →
      chartB g (e (π x)) u u≤0→chartB g (e (π x)) u (Vp (e (π x)))≤0→
      (1/2:ℝ)≤fderiv ℝ (τ∘A.symm∘e.symm) (e (π x)) u) →
    ∃ (W : Set X) (r : ℝ) (φ : X×ℝ→X),
      IsOpen W∧x₀∈W∧W⊆U∧0<r∧ContinuousOn φ (W×ˢIcc (-r) r) ∧
      (∀ x∈W,φ (x,0)=x) ∧
      ∀ x∈W,∀ t∈Icc (-r) r,φ (x,t)∈U ∧ τ (φ (x,t))=τ x+t ∧
        let z := e (π (φ (x,t)))
        0<k z ∧ HasDerivAt (fun s=>e (π (φ (x,s)))) (k z•Vp z) t ∧
        (t<0→Chronological H.g H.timeDirection (π (φ (x,t))) (π x))∧
        (0<t→Chronological H.g H.timeDirection (π x) (π (φ (x,t)))) := by
  intro e g a Vp k margin
  let P := actualS1PhysicalOpenExtendedChart p
  let F := A.trans P
  have FS : U⊆F.source := by
    intro x X
    refine ⟨US X,?_⟩
    change A x∈(extChartAt STModel p).source
    rw [←read (US X)]
    exact src X
  let J := F '' U
  have Jo : IsOpen J := F.isOpen_image_of_subset_source Uo FS
  have JT : J⊆F.target := by rintro _ ⟨x,X,rfl⟩; exact F.map_source (FS X)
  have E (x : X) (Y : x∈F.source) : F x=e (π x) := by
    change e (A x)=e (π x)
    rw [read Y.1]
  have inv (z : SpaceTimeModel) (Z : z∈J) : F.symm z∈U := by
    obtain ⟨x,X,rfl⟩ := Z
    rwa [F.left_inv (FS X)]
  have ET (z : SpaceTimeModel) (Z : z∈J) : z∈e.target := (JT Z).1
  let B := A '' U
  have Bo : IsOpen B := A.isOpen_image_of_subset_source Uo US
  have EB : MapsTo e.symm J B := by
    rintro _ ⟨x,X,rfl⟩
    exact ⟨x,X,e.left_inv (FS X).2 |>.symm⟩
  have sτ : ContDiffOn ℝ ∞ (τ∘F.symm) J := contMDiffOn_iff_contDiffOn.mp
    (τS.comp ((contMDiffOn_extChartAt_symm p).mono ET) EB)
  have Vd : ContDiffOn ℝ ∞ Vp J := fun z Z=>(VS p z (ET z Z)).contDiffWithinAt
  have Bt (y : M) (Y : y∈B) : H.g y (V y) (V y)<0 := by
    obtain ⟨x,X,rfl⟩ := Y
    rw [←read (US X)]
    exact (fut x X).1
  obtain ⟨_,_,_,aPos,_⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p B Bo Bt VS
  have Pos (z : SpaceTimeModel) (Z : z∈J) : ∀ w≠(0:SpaceTimeModel),0<chartB a z w w :=
    aPos z ⟨ET z Z,EB Z⟩
  have timelike (z : SpaceTimeModel) (Z : z∈J) : chartB g z (Vp z) (Vp z)<0 := by
    obtain ⟨x,X,rfl⟩ := Z
    have E' := E x (FS X)
    rw [E']
    have H' := (chartTimelike_iff H.g H.timeDirection p _ (e.map_source (src X)) (Vp (e (π x)))).mpr
    have F' : FutureTimelike H.g H.timeDirection (e.symm (e (π x)))
        (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e (π x)) (Vp (e (π x)))) := by
      have C : mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e (π x)) (Vp (e (π x))) =
          V (e.symm (e (π x))) := writtenTime_read V p _ (e.map_source (src X))
      rw [C,e.left_inv (src X)]
      exact fut x X
    exact (H' F').1
  have M (z : SpaceTimeModel) (Z : z∈J) (u : SpaceTimeModel) :
      chartB a z u u=1→chartB g z u u≤0→chartB g z u (Vp z)≤0→
        (1/2:ℝ)≤fderiv ℝ (τ∘F.symm) z u := by
    obtain ⟨x,X,rfl⟩ := Z
    change _→_→_→(1/2:ℝ)≤fderiv ℝ (τ∘A.symm∘e.symm) (F x) u
    rw [E x (FS X)]
    exact margin x X u
  obtain ⟨W,R,φ,Wo,xW,_,R0,C,zero,run⟩ :=
    actualS1_true_local_inverse_temporal_read_constructs_a_real_labelled_unit_clock_motion
      F x₀ (FS X₀) J Jo JT ⟨x₀,X₀,rfl⟩ g a τ sτ Vp Vd timelike Pos M
  let r := R/2
  have r0 : 0<r := half_pos R0
  have rR : r<R := half_lt_self R0
  have inc : Icc (-r) r⊆Ioo (-R) R := fun t T=>⟨(neg_lt_neg rR).trans_le T.1,T.2.trans_lt rR⟩
  have run' (x : X) (X : x∈W) (t : ℝ) (T : t∈Ioo (-R) R) :
      φ (x,t)∈U ∧ τ (φ (x,t))=τ x+t ∧
      let z := e (π (φ (x,t)))
      0<k z ∧ HasDerivAt (fun s=>e (π (φ (x,s)))) (k z•Vp z) t := by
    obtain ⟨Y,Z,T',v,_,sgn⟩ := run x X t T
    have U' : φ (x,t)∈U := by
      convert inv _ Z using 1
      exact (F.left_inv Y).symm
    have N : (fun s=>F (φ (x,s)))=ᶠ[𝓝 t](fun s=>e (π (φ (x,s)))) :=
      (isOpen_Ioo.eventually_mem T).mono (fun s S=>E _ (run x X s S).1)
    have Tm := timelike (F (φ (x,t))) Z
    change chartB g _ (k (F (φ (x,t))) • Vp (F (φ (x,t)))) (Vp (F (φ (x,t))))<0 at sgn
    simp only [map_smul] at sgn
    have sign : 0<k (F (φ (x,t))) := by
      by_contra H'
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt H') Tm.le)) sgn
    refine ⟨U',T',?_⟩
    rw [←E _ Y]
    exact ⟨sign,v.congr_of_eventuallyEq N.symm⟩
  refine ⟨W,r,φ,Wo,xW,fun x X=>?_ ,r0,C.mono (fun _ P=>⟨P.1,Ioo_subset_Icc_self (inc P.2)⟩),zero,?_⟩
  · have Z := (run' x X 0 ⟨neg_lt_zero.mpr R0,R0⟩).1
    rwa [zero x X] at Z
  · intro x X t T
    obtain ⟨U',Cl,S,D⟩ := run' x X t (inc T)
    refine ⟨U',Cl,S,D,?_,?_⟩
    all_goals
      intro B'
    · have L : Icc t 0⊆Ioo (-R) R := fun s S=>⟨(inc T).1.trans_le S.1,S.2.trans_lt R0⟩
      have C' : ContinuousOn (fun s=>e (π (φ (x,s)))) (Icc t 0) :=
        fun s S=>(run' x X s (L S)).2.2.2.continuousAt.continuousWithinAt
      have J := H.actualS1_true_vertical_native_subsegment_gives_original_chronology π p V
        (fun s=>φ (x,s)) t 0 B' (fun s S=>src (run' x X s (L S)).1) C'
        (fun s=>k (e (π (φ (x,s))))) (fun s S=>(run' x X s (L S)).2.2.1)
        (fun s S=>fut _ (run' x X s (L S)).1)
        (fun s S=>(run' x X s (L (Ioo_subset_Icc_self S))).2.2.2)
      rwa [zero x X] at J
    · have L : Icc 0 t⊆Ioo (-R) R := fun s S=>⟨(neg_lt_zero.mpr R0).trans_le S.1,S.2.trans_lt (inc T).2⟩
      have C' : ContinuousOn (fun s=>e (π (φ (x,s)))) (Icc 0 t) :=
        fun s S=>(run' x X s (L S)).2.2.2.continuousAt.continuousWithinAt
      have J := H.actualS1_true_vertical_native_subsegment_gives_original_chronology π p V
        (fun s=>φ (x,s)) 0 t B' (fun s S=>src (run' x X s (L S)).1) C'
        (fun s=>k (e (π (φ (x,s))))) (fun s S=>(run' x X s (L S)).2.2.1)
        (fun s S=>fut _ (run' x X s (L S)).1)
        (fun s S=>(run' x X s (L (Ioo_subset_Icc_self S))).2.2.2)
      rwa [zero x X] at J

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_original_temporal_window_constructs_its_own_physical_vertical

