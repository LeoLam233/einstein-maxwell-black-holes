import integration_tod3.SpinActualTheSameLocalPhysicalMaxwellRepresentativesBuildAFiniteFixedInwardRoomFamilyOverTheTrueCompactSeamBand
import integration_tod3.RestActualSpatialTwoformCofactor
import integration_tod3.RestActualAtlasLapseCurrent
import integration_tod3.RestActualPhysicalVectorDivergenceProduction

/-! A true compact inward room has an actual Gram, a stationary
covector and the two clock-free horizontal two-forms. The oriented
cofactor law and two ordinary raisings give the exact two vector
registrations required at each interior point of that room. In
particular, agreement of separate inward vector extensions is not an
extra premise. Nothing is computed by evaluating Maxwell on the copy. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_same_registered_compact_Gram_shift_and_original_two_forms_build_their_two_true_inward_vectors_in_one_physical_room
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (W : Set SpaceModel) (Wo : IsOpen W) (Wp : A.chart p p∈W) (Wt : W⊆(A.chart p).target)
    (T₀ : SpaceModel→ℝ) (Ts : ContDiffOn ℝ ∞ T₀ W)
    (B Ω : SpatialCov2) (b : SpaceModel→Tangent) (ε : ℝ)
    (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) W)
    (Ωs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>Ω y i j) W)
    (bs : ∀ i,ContDiffOn ℝ ∞ (fun y=>b y i) W)
    (Balt : ∀ y∈W,∀ i j,B y i j= -B y j i) :
    let C := A.restrictOpen U Uo
    let h := A.metric p
    let E₀ := fun y i=>ε*restActualSpatialCyclicDensity (B y) i/actualHorizontalChartDensity h y
    let Z₀ := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ ((h y)⁻¹ *ᵥ b y))
    (∀ (x : U) y,y∈(C.chart x).target→
      let F := A.transition x.val p
      let L := actualSpatialJacobian F y
      (A.chart x.val).symm y∈(A.chart p).source→F y∈W→
      let k := C.metric x y
      T₀ (F y)=t ((C.chart x).symm y).val ∧
      (∃ ε₀ : ℝ, ε₀*L.det=ε*|L.det| ∧
        ∀ i,E.vector x y i=ε₀*restActualSpatialCyclicDensity (L.transpose*B (F y)*L) i/
          actualHorizontalChartDensity (C.metric x) y) ∧
      (Z.vector x y).ofLp=k⁻¹ *ᵥ ((L.transpose*Ω (F y)*L) *ᵥ (k⁻¹ *ᵥ (L.transpose *ᵥ b (F y))))) →
    ∃ S : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p,
      S.W=W ∧ S.t₀=T₀ ∧ S.E₀=E₀ ∧ S.Z₀=Z₀ := by
  intro C h E₀ Z₀ registered
  have dh (y : SpaceModel) (hy : y∈W) : 0<(h y).det := A.metricPositive p y (Wt hy)
  have hs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) W := (A.metricSmooth p i j).mono Wt
  have rhoS : ContDiffOn ℝ ∞ (actualHorizontalChartDensity h) W :=
    (actualMatrix_det_contDiffOn W h hs).sqrt (fun y hy=>(dh y hy).ne')
  have hi (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>(h y)⁻¹ i j) W :=
    actualMatrix_inverse_coefficient_contDiffOn W h hs (fun y hy=>(dh y hy).ne') i j
  have eS (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>E₀ y i) W :=
    (contDiffOn_const.mul (Bs (actualSpatialNext i) (actualSpatialPrev i))).div rhoS
      (fun y hy=>(Real.sqrt_pos.mpr (dh y hy)).ne')
  have zS (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>Z₀ y i) W := by
    change ContDiffOn ℝ ∞ (fun y=>∑ j : Ix3,(h y)⁻¹ i j*
      (∑ k : Ix3,Ω y j k*(∑ l : Ix3,(h y)⁻¹ k l*b y l))) W
    exact ContDiffOn.sum (fun j _=>(hi i j).mul (ContDiffOn.sum
      (fun k _=>(Ωs j k).mul (ContDiffOn.sum (fun l _=>(hi k l).mul (bs l))))))
  let S : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p := {
    W := W
    openW := Wo
    center := Wp
    target := Wt
    t₀ := T₀
    E₀ := E₀
    Z₀ := Z₀
    tSmooth := Ts
    eSmooth := eS
    zSmooth := zS
    samePhysical := by
      intro x y hy F xp yp
      let k := C.metric x y
      let L := actualSpatialJacobian F y
      let w := F y
      have hy' : y∈(A.chart x.val).target := by
        have q : y∈A.halfWrittenTarget U x.val := A.restrictOpenChart_target U Uo x ▸ hy
        exact q.1
      let u := (A.chart x.val).symm y
      have ux : u∈(A.chart x.val).source := (A.chart x.val).map_target hy'
      have gram : k=L.transpose*h w*L := by
        have Q := A.metricTransition x.val p u ⟨ux,xp⟩
        change A.metric x.val ((A.chart x.val) ((A.chart x.val).symm y))=
          actualNativeSpatialMetricPull h F ((A.chart x.val) ((A.chart x.val).symm y)) at Q
        rw [(A.chart x.val).right_inv hy'] at Q
        exact Q
      have hu : IsUnit (h w).det := isUnit_iff_ne_zero.mpr (dh w yp).ne'
      have ju : IsUnit L.det := by
        apply isUnit_iff_ne_zero.mpr
        intro jz
        have gd := congrArg Matrix.det gram
        rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,jz,zero_mul,zero_mul] at gd
        exact (C.metricPositive x y hy).ne' gd
      obtain ⟨T,⟨ε₀,sgn,eRows⟩,zRows⟩ := registered x y hy xp yp
      have eV : L *ᵥ (E.vector x y).ofLp=E₀ w := by
        have Eo : (E.vector x y).ofLp=
            (fun i=>ε₀*restActualSpatialCyclicDensity (L.transpose*B w*L) i/
              Real.sqrt ((L.transpose*h w*L).det)) := by
          funext i
          have kD : (C.metric x y).det=(L.transpose*h w*L).det := congrArg Matrix.det gram
          have d := eRows i
          change E.vector x y i=ε₀*restActualSpatialCyclicDensity (L.transpose*B w*L) i/
            Real.sqrt ((C.metric x y).det) at d
          rwa [kD] at d
        rw [Eo]
        exact rest_actual_oriented_spatial_cyclic_true_vector_coordinates
          (h w) (B w) L ε₀ ε (dh w yp) ju sgn (Balt w yp)
      have zV : L *ᵥ (Z.vector x y).ofLp=Z₀ w := by
        let v := k⁻¹ *ᵥ (L.transpose *ᵥ b w)
        let v₀ := (h w)⁻¹ *ᵥ b w
        have shift : L *ᵥ v=v₀ := rest_mass_spatial_raising_same_Gram_recharts (h w) k L hu ju gram (b w)
        have curl : (L.transpose*Ω w*L) *ᵥ v=L.transpose *ᵥ (Ω w *ᵥ v₀) := by
          rw [←shift]
          simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
        have Zr : (Z.vector x y).ofLp=k⁻¹ *ᵥ ((L.transpose*Ω w*L) *ᵥ v) := zRows
        rw [Zr,curl]
        exact rest_mass_spatial_raising_same_Gram_recharts (h w) k L hu ju gram (Ω w *ᵥ v₀)
      have pull (v c : Tangent) (hf : L *ᵥ v=c) : L⁻¹ *ᵥ c=v := by
        rw [←hf,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ju,Matrix.one_mulVec]
      exact ⟨T,pull _ _ eV,pull _ _ zV⟩ }
  exact ⟨S,rfl,rfl,rfl,rfl⟩

#print axioms actual_spin_the_same_registered_compact_Gram_shift_and_original_two_forms_build_their_two_true_inward_vectors_in_one_physical_room
end
end EMClassification.Tod3.SpinEnd
