import C30RSeatSpin.OriginalPhysicalTheTrueAngularColumnsAndTheirOrientedPhysicalNormalCarryTheSameSpinCocycleIntoTheOldCutAtlas

/-! An original boundary immersion is measured with the same old spatial
metric, not with a separately chosen angular metric. Its actual angular
and receiving-chart derivatives define the two positive frame columns.
The topological sphere marking serves only to lift the resulting true
rotation; it does not supply any differentiable information. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology PairedGeometry SpinClifford Tod4 RestHarmonic
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace Ang Y]

def actualOldBoundaryAngularWriter (A : ActualSpatialMetricAtlas X) (f : C(Y,X))
    (i : Y) (p : X) : Ang→SpaceModel := A.chart p ∘ f ∘ (chartAt Ang i).symm

def actualOldBoundaryAngularWindow (A : ActualSpatialMetricAtlas X) (f : C(Y,X))
    (i : Y) (p : X) : Set Ang :=
  (chartAt Ang i).target∩(chartAt Ang i).symm ⁻¹' (f ⁻¹' (A.chart p).source)

namespace ActualPhysicalBoundaryImmersion
variable {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}
variable {f : C(Y,X)}

theorem window_open (i : Y) (p : X) : IsOpen (actualOldBoundaryAngularWindow A f i p) :=
  (chartAt Ang i).symm.continuousOn.isOpen_inter_preimage (chartAt Ang i).open_target
    ((A.chart p).open_source.preimage f.continuous)

theorem window_contains (i : Y) (p : X) {x : Y} (hi : x∈(chartAt Ang i).source)
    (hp : f x∈(A.chart p).source) : chartAt Ang i x∈actualOldBoundaryAngularWindow A f i p := by
  exact ⟨(chartAt Ang i).map_source hi,by simpa only [mem_preimage,(chartAt Ang i).left_inv hi] using hp⟩

theorem writer_point (i : Y) (p : X) {x : Y} (hi : x∈(chartAt Ang i).source) :
    actualOldBoundaryAngularWriter A f i p (chartAt Ang i x)=A.chart p (f x) := by
  simp only [actualOldBoundaryAngularWriter,Function.comp_apply,(chartAt Ang i).left_inv hi]

def deriv (A : ActualSpatialMetricAtlas X) (f : C(Y,X)) (i : Y) (p : X) (z : Ang) :
    Ang→L[ℝ]SpaceModel := fderiv ℝ (actualOldBoundaryAngularWriter A f i p) z

def coframe (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
    (f : C(Y,X)) (i : Y) (p : X) (z : Ang) : SpinRealMatrix :=
  let y := actualOldBoundaryAngularWriter A f i p z
  actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)

def row (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
    (f : C(Y,X)) (i : Y) (p : X) (z : Ang) (k : Ix3) : Ang→L[ℝ]ℝ :=
  ∑ j : Ix3, coframe A o f i p z k j • ((PiLp.proj 2 (fun _ : Ix3=>ℝ) j).comp (deriv A f i p z))

def column (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
    (f : C(Y,X)) (i : Y) (p : X) (z u : Ang) : Tangent := fun k=>row A o f i p z k u

theorem column_eq (i : Y) (p : X) (z u : Ang) :
    column A o f i p z u=(coframe A o f i p z).mulVec (fun k=>deriv A f i p z u k) := by
  funext k
  simp [column,row,Matrix.mulVec,dotProduct,smul_eq_mul]

def gram (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
    (f : C(Y,X)) (i : Y) (p : X) (z : Ang) : Ang→L[ℝ] Ang→L[ℝ]ℝ :=
  ∑ k : Ix3,(row A o f i p z k).smulRight (row A o f i p z k)

theorem gram_eq (i : Y) (p : X) (z u v : Ang) :
    gram A o f i p z u v=dot (column A o f i p z u) (column A o f i p z v) := by
  simp [gram,dot,column,Fin.sum_univ_three,smul_eq_mul]

variable (smooth : ∀ i p,ContDiffOn ℝ ∞ (actualOldBoundaryAngularWriter A f i p)
    (actualOldBoundaryAngularWindow A f i p))
variable (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
variable (sym : ∀p z,z∈(A.chart p).target→∀ a b,A.metric p z a b=A.metric p z b a)
variable (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)

include sym pos in
private theorem coframe_continuous (p : X) :
    ContinuousOn (fun z=>actualPhysicalOrientedSpinCoframe (o.sign p z) (A.metric p z))
      (A.chart p).target := by
  let O := (A.chart p).target
  have sc : ContinuousOn (o.sign p) O := fun y hy=>
    (continuousAt_const.congr_of_eventuallyEq (o.signLocal p y hy)).continuousWithinAt
  have D : Continuous (fun y : O=>actualSpinFrameOrientation (o.sign p y.val)) := by
    unfold actualSpinFrameOrientation
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    by_cases hi : i=0
    · simp only [hi,ite_true]
      exact continuousOn_iff_continuous_domRestrict.mp sc
    · simp only [hi,ite_false]
      exact continuous_const
  have s₀ := (actual_native_spin_frames_smooth O (A.metric p) (A.metricSmooth p) (sym p) (pos p)).1
  have N : Continuous (fun y : O=>actualSpinCoframe (A.metric p y.val)) := by
    apply continuous_matrix
    intro j k
    exact continuousOn_iff_continuous_domRestrict.mp (s₀ j k).continuousOn
  exact continuousOn_iff_continuous_domRestrict.mpr (D.matrix_mul N)

include smooth sym pos in
theorem column_continuous (i : Y) (p : X) (u : Ang→Ang) (W : Set Ang)
    (inside : W⊆actualOldBoundaryAngularWindow A f i p) (hu : ContinuousOn u W) :
    ContinuousOn (fun z=>column A o f i p z (u z)) W := by
  have fee : MapsTo (actualOldBoundaryAngularWriter A f i p) W (A.chart p).target := fun z hz=>
    (A.chart p).map_source (inside hz).2
  have cc : ContinuousOn (coframe A o f i p) W :=
    (coframe_continuous (A:=A) (o:=o) sym pos p).comp ((smooth i p).continuousOn.mono inside) fee
  have dc : ContinuousOn (deriv A f i p) W :=
    ((smooth i p).continuousOn_fderiv_of_isOpen (window_open (A:=A) (f:=f) i p)
      (by simp : (1:ℕ∞ω)≤∞)).mono inside
  let a (z : W) := coframe A o f i p z.val
  let b (z : W) : Tangent := fun k=>deriv A f i p z.val (u z.val) k
  have ac : Continuous a := continuousOn_iff_continuous_domRestrict.mp cc
  have dc' : Continuous (fun z : W=>deriv A f i p z.val) :=
    continuousOn_iff_continuous_domRestrict.mp dc
  have uc' : Continuous (fun z : W=>u z.val) :=
    continuousOn_iff_continuous_domRestrict.mp hu
  have app : Continuous (fun z : W=>deriv A f i p z.val (u z.val)) := dc'.clm_apply uc'
  have bc : Continuous b := by
    apply continuous_pi
    intro k
    let πk : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
    exact πk.continuous.comp app
  apply continuousOn_iff_continuous_domRestrict.mpr
  have cb : Continuous (fun z : W => (a z).mulVec (b z)) := by
    apply continuous_pi
    intro k
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ fun j _=>
      ((continuous_apply j).comp ((continuous_apply k).comp ac)).mul ((continuous_apply j).comp bc)
  exact cb.congr (fun z=>(column_eq i p z.val (u z.val)).symm)

variable [IsManifold Jℝ ∞ Y]

include smooth in
theorem angular_derivative (i j : Y) (p : X) {x : Y}
    (hi : x∈(chartAt Ang i).source) (hj : x∈(chartAt Ang j).source) (hp : f x∈(A.chart p).source) :
    deriv A f i p (chartAt Ang i x)=
      (deriv A f j p (chartAt Ang j x)).comp (actualNativeAngularRechartDerivative i j x) := by
  let E := chartAt Ang i
  let F := chartAt Ang j
  let T := F ∘ E.symm
  let O := E.target∩E.symm ⁻¹' F.source
  have oo : IsOpen O := E.symm.continuousOn.isOpen_inter_preimage E.open_target F.open_source
  have xo : E x∈O := ⟨E.map_source hi,by simpa only [mem_preimage,E.left_inv hi] using hj⟩
  have val : T (E x)=F x := by simp [T,E.left_inv hi]
  have D := the_actual_two_angular_charts_have_their_native_smooth_transition_on_the_whole_original_overlap i j
  have C₁ : DifferentiableAt ℝ T (E x) := (D.contDiffAt (oo.mem_nhds xo)).differentiableAt (by simp)
  have C₂ : DifferentiableAt ℝ (actualOldBoundaryAngularWriter A f j p) (T (E x)) := by
    rw [val]
    exact ((smooth j p).contDiffAt ((window_open j p).mem_nhds (window_contains j p hj hp))).differentiableAt (by simp)
  have germ : ((actualOldBoundaryAngularWriter A f j p) ∘ T)=ᶠ[𝓝 (E x)]actualOldBoundaryAngularWriter A f i p := by
    filter_upwards [oo.eventually_mem xo] with z hz
    change A.chart p (f (F.symm (F (E.symm z))))=A.chart p (f (E.symm z))
    rw [F.left_inv hz.2]
  simpa only [deriv,actualNativeAngularRechartDerivative,val] using
    ((C₂.hasFDerivAt.comp (E x) C₁.hasFDerivAt).congr_of_eventuallyEq germ.symm).fderiv

include smooth in
theorem angular_column (i j : Y) (p : X) {x : Y}
    (hi : x∈(chartAt Ang i).source) (hj : x∈(chartAt Ang j).source) (hp : f x∈(A.chart p).source) (u : Ang) :
    column A o f j p (chartAt Ang j x) (actualNativeAngularRechartDerivative i j x u)=
      column A o f i p (chartAt Ang i x) u := by
  have de := DFunLike.congr_fun (angular_derivative smooth i j p hi hj hp) u
  simp only [ContinuousLinearMap.comp_apply] at de
  rw [column_eq,column_eq,←de]
  unfold coframe
  rw [writer_point j p hj,writer_point i p hi]

include smooth unit sym pos in
theorem receiving_column (i : Y) (p q : X) {x : Y}
    (hi : x∈(chartAt Ang i).source) (hp : f x∈(A.chart p).source) (hq : f x∈(A.chart q).source) (u : Ang) :
    column A o f i q (chartAt Ang i x) u=
      (A.signedSpinRotation o p q (A.chart p (f x))).mulVec (column A o f i p (chartAt Ang i x) u) := by
  let z := chartAt Ang i x
  let H := actualOldBoundaryAngularWriter A f i p
  let R := A.signedSpinRotation o p q (A.chart p (f x))
  let T := fderiv ℝ (A.transition p q) (A.chart p (f x))
  let P := coframe A o f i p z
  let Q := coframe A o f i q z
  have zo := window_contains (f:=f) i p hi hp
  have O := window_open (A:=A) (f:=f) i p
  have dp := ((smooth i p).contDiffAt (O.mem_nhds zo)).differentiableAt (by simp)
  have sp : DifferentiableAt ℝ (A.transition p q) (H z) := by
    rw [show H z=A.chart p (f x) from writer_point i p hi]
    exact A.transitionDiff p q (f x) ⟨hp,hq⟩
  have germ : (A.transition p q ∘ H)=ᶠ[𝓝 z]actualOldBoundaryAngularWriter A f i q := by
    filter_upwards [O.eventually_mem zo] with w hw
    change A.chart q ((A.chart p).symm (A.chart p (f ((chartAt Ang i).symm w))))=
      A.chart q (f ((chartAt Ang i).symm w))
    rw [(A.chart p).left_inv hw.2]
  have eq : deriv A f i q z=T.comp (deriv A f i p z) := by
    have e := ((sp.hasFDerivAt.comp z dp.hasFDerivAt).congr_of_eventuallyEq germ.symm).fderiv
    change fderiv ℝ (actualOldBoundaryAngularWriter A f i q) z =
      (fderiv ℝ (A.transition p q) (H z)).comp (fderiv ℝ H z) at e
    rw [show H z=A.chart p (f x) from writer_point i p hi] at e
    exact e
  have pt := (A.chart p).map_source hp
  have qt := (A.chart q).map_source hq
  have h := (A.signed_rotation_reads_true_overlap o hp hq
    (unit p _ pt) (unit q _ qt) (sym p _ pt) (sym q _ qt) (pos p _ pt) (pos q _ qt)).2.2
  have rt : Q*actualSpatialTransferMatrix T=R*P := by
    dsimp only [P,Q,coframe,R,ActualSpatialMetricAtlas.signedSpinRotation,T]
    rw [writer_point i q hi,writer_point i p hi,A.transition_reads hp]
    exact h
  rw [column_eq,column_eq,eq]
  change Q.mulVec (fun k=>T (deriv A f i p z u) k)=R.mulVec (P.mulVec (fun k=>deriv A f i p z u k))
  rw [←actual_spatial_transfer_vector T _,Matrix.mulVec_mulVec,rt,←Matrix.mulVec_mulVec]

private theorem dot_product_eq (u v : Tangent) : dot u v=dotProduct u v := by
  simp [dot,dotProduct,Fin.sum_univ_three]

private theorem dot_under_rotation (R : SpinRealMatrix) (h : R.transpose*R=1) (u v : Tangent) :
    dot (R.mulVec u) (R.mulVec v)=dot u v := by
  rw [dot_product_eq,dot_product_eq,
    dotProduct_comm (R.mulVec u),←Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec,h,Matrix.one_mulVec,dotProduct_comm]

include smooth unit sym pos in
theorem nativeGram_is_independent_of_the_old_receiving_chart (i : Y) (p q : X) {x : Y}
    (hi : x∈(chartAt Ang i).source) (hp : f x∈(A.chart p).source) (hq : f x∈(A.chart q).source)
    (u v : Ang) : gram A o f i q (chartAt Ang i x) u v=gram A o f i p (chartAt Ang i x) u v := by
  have pt := (A.chart p).map_source hp
  have qt := (A.chart q).map_source hq
  have ortho := (A.signed_rotation_reads_true_overlap o hp hq
    (unit p _ pt) (unit q _ qt) (sym p _ pt) (sym q _ qt) (pos p _ pt) (pos q _ qt)).1
  rw [gram_eq,gram_eq,receiving_column smooth unit sym pos i p q hi hp hq u,
    receiving_column smooth unit sym pos i p q hi hp hq v]
  apply dot_under_rotation
  dsimp only [ActualSpatialMetricAtlas.signedSpinRotation]
  rw [A.transition_reads hp]
  exact ortho

def intrinsic (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A) (f : C(Y,X))
    (x : Y) : Ang→L[ℝ] Ang→L[ℝ]ℝ := gram A o f x (f x) (chartAt Ang x x)

def written (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A) (f : C(Y,X))
    (i : Y) (z : Ang) : Ang→L[ℝ] Ang→L[ℝ]ℝ := gram A o f i (f ((chartAt Ang i).symm z)) z

include smooth unit sym pos in
theorem written_at (i : Y) (p : X) {x : Y} (hi : x∈(chartAt Ang i).source)
    (hp : f x∈(A.chart p).source) (u v : Ang) :
    written A o f i (chartAt Ang i x) u v=gram A o f i p (chartAt Ang i x) u v := by
  unfold written
  rw [(chartAt Ang i).left_inv hi]
  exact nativeGram_is_independent_of_the_old_receiving_chart smooth unit sym pos i p (f x) hi hp (A.memSource _) u v

include smooth unit sym pos in
theorem actual_angle_metric_continuous (i : Y) (u v : Ang) :
    ContinuousOn (fun z=>written A o f i z u v) (chartAt Ang i).target := by
  intro z hz
  let x := (chartAt Ang i).symm z
  let p := f x
  have zo : z∈actualOldBoundaryAngularWindow A f i p := ⟨hz,A.memSource p⟩
  have cc (w : Ang) := column_continuous (A:=A) (o:=o) (f:=f) smooth sym pos i p (fun _=>w) _ Subset.rfl continuousOn_const
  have co (w : Ang) := ((cc w) z zo).continuousAt ((window_open i p).mem_nhds zo)
  have dd : ContinuousAt (fun a=>dot (column A o f i p a u) (column A o f i p a v)) z := by
    have k (w : Ang) (j : Ix3) : ContinuousAt (fun a : Ang=>column A o f i p a w j) z :=
      (continuous_apply j).continuousAt.comp (co w)
    unfold dot
    exact (((k u 0).mul (k v 0)).add ((k u 1).mul (k v 1))).add ((k u 2).mul (k v 2))
  refine (dd.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [(window_open i p).eventually_mem zo] with a ha
  let y := (chartAt Ang i).symm a
  have hy := (chartAt Ang i).map_target ha.1
  have hold := (chartAt Ang i).right_inv ha.1
  have eq := written_at (o:=o) smooth unit sym pos i p (x:=y) hy ha.2 u v
  rw [hold,gram_eq] at eq
  exact eq

include smooth in
theorem actual_angle_metric_exact_read (i : Y) {x : Y} (hi : x∈(chartAt Ang i).source)
    (u v : Ang) :
    intrinsic A o f x (mfderiv Jℝ Jℝ (chartAt Ang i).symm (chartAt Ang i x) u)
      (mfderiv Jℝ Jℝ (chartAt Ang i).symm (chartAt Ang i x) v)=written A o f i (chartAt Ang i x) u v := by
  have hx := mem_chart_source Ang x
  have reduce (w : Ang) : mfderiv Jℝ Jℝ (chartAt Ang i).symm (chartAt Ang i x) w=
      actualNativeAngularRechartDerivative i x x w := by
    let U := actualNativeAngularTangentTrivialization x
    let d := actualNativeAngularRechartDerivative i x x w
    let b := actualNativeAngularTangentInverse x x d
    have rd := congrArg Prod.snd (U.apply_mk_symm (show x∈U.baseSet from hx) d)
    change (U b).2=d at rd
    rw [actual_native_angular_tangent_rows_are_the_same_true_chart_derivatives_from_the_own_base_room] at rd
    change actualNativeAngularRechartDerivative x x x b.2=d at rd
    rw [actual_native_angular_rechart_derivative_is_its_own_identity_in_the_same_chart x x hx] at rd
    change b.2=d at rd
    have e := (actual_native_tangent_columns_in_the_old_angular_room_and_the_inverse_are_the_real_two_chart_derivatives
      i x hi w (actualNativeAngularTangentInverse i x w) rfl).1
    rw [←e,←the_actual_angular_rechart_derivative_carries_the_identical_physical_tangent_inverse_from_one_true_room_to_the_other
      i x x hi hx w]
    exact rd
  rw [reduce u,reduce v]
  unfold intrinsic written
  rw [(chartAt Ang i).left_inv hi,gram_eq,gram_eq,
    angular_column smooth i x (f x) hi hx (A.memSource _) u,
    angular_column smooth i x (f x) hi hx (A.memSource _) v]

include unit sym pos in
theorem actual_angle_metric_pos
    (rank : ∀x : Y,Injective (deriv A f x (f x) (chartAt Ang x x)))
    (x : Y) (u : Ang) (hu : u≠0) : 0 < intrinsic A o f x u u := by
  let p := f x
  let z := chartAt Ang x x
  have hx := mem_chart_source Ang x
  have pt := (A.chart p).map_source (A.memSource p)
  let F := actualPhysicalOrientedSpinFrame (o.sign p (A.chart p p)) (A.metric p (A.chart p p))
  have h := (actual_same_metric_oriented_frame_pair _ (unit p _ pt) _ (sym p _ pt) (pos p _ pt)).2.1
  have inv : F*coframe A o f x p z=1 := by
    unfold coframe
    rw [writer_point x p hx]
    exact h
  let q : Tangent := column A o f x p z u
  have qn : q≠0 := by
    intro zeroQ
    have zero0 : (fun k=>deriv A f x p z u k)=0 := by
      have eq := congrArg (fun v : Tangent=>F.mulVec v) zeroQ
      dsimp only [q] at eq
      rw [column_eq,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,Matrix.mulVec_zero] at eq
      exact eq
    have d0 : deriv A f x p z u=0 := by
      ext k
      exact congrFun zero0 k
    exact hu (rank x (by rw [map_zero,d0]))
  change 0<gram A o f x p z u u
  rw [gram_eq]
  change 0<dot q q
  by_contra H
  have sum : q 0*q 0+q 1*q 1+q 2*q 2≤0 := le_of_not_gt H
  have x0 : q 0=0 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 1),sq_nonneg (q 2)]
  have x1 : q 1=0 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 1),sq_nonneg (q 2)]
  have x2 : q 2=0 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 1),sq_nonneg (q 2)]
  apply qn
  funext k
  fin_cases k
  · exact x0
  · exact x1
  · exact x2

end ActualPhysicalBoundaryImmersion

theorem the_same_genuine_boundary_immersion_of_the_actual_angular_sphere_pulls_back_the_original_metric_and_produces_its_local_boundary_spin
    [IsManifold Jℝ ∞ Y] [CompactSpace Y] [T2Space Y] [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y]
    (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A) (f : C(Y,X))
    (smooth : ∀ i p,ContDiffOn ℝ ∞ (actualOldBoundaryAngularWriter A f i p)
        (actualOldBoundaryAngularWindow A f i p))
    (rank : ∀x : Y,Injective (ActualPhysicalBoundaryImmersion.deriv A f x (f x) (chartAt Ang x x)))
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ a b,A.metric p z a b=A.metric p z b a)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (sphere : Y≃ₜ actualTopologicalAngularStandardSphere) (origin : Y) :
    Nonempty (ActualOriginalLocalBoundarySpinFrames A o f Y) := by
  let γ := ActualPhysicalBoundaryImmersion.intrinsic A o f
  let K := ActualPhysicalBoundaryImmersion.written A o f
  have read (i x : Y) (hi : x∈(chartAt Ang i).source) (u v : Ang) :
      γ x (mfderiv Jℝ Jℝ (chartAt Ang i).symm (chartAt Ang i x) u)
        (mfderiv Jℝ Jℝ (chartAt Ang i).symm (chartAt Ang i x) v)=K i (chartAt Ang i x) u v :=
    ActualPhysicalBoundaryImmersion.actual_angle_metric_exact_read (o:=o) smooth i hi u v
  obtain ⟨S,L,Lread,Lcycle⟩ :=
    the_same_actual_measured_angular_sphere_produces_a_continuous_unit_stable_spin_lift_of_its_original_metric_tangent_atlas
      sphere origin γ (ActualPhysicalBoundaryImmersion.actual_angle_metric_pos unit sym pos rank)
      (by intro x u v; simp only [γ,ActualPhysicalBoundaryImmersion.intrinsic,ActualPhysicalBoundaryImmersion.gram_eq,dot,mul_comm])
      K (ActualPhysicalBoundaryImmersion.actual_angle_metric_continuous smooth unit sym pos) read
  let V := ActualPhysicalBoundaryImmersion.column A o f
  let a (i : Y) (p : X) (y : Y) := V i p (chartAt Ang i y) (S.physicalA i y)
  let b (i : Y) (p : X) (y : Y) := V i p (chartAt Ang i y) (S.physicalB i y)
  have cc (i : Y) (p : X) (w : Ang→Ang) (cw : ContinuousOn w (S.D i)) :
      ContinuousOn (fun y=>V i p (chartAt Ang i y) (w (chartAt Ang i y))) (S.U i∩f ⁻¹' (A.chart p).source) := by
    let W := actualOldBoundaryAngularWindow A f i p ∩ S.D i
    have d : ContinuousOn (fun z=>V i p z (w z)) W :=
      ActualPhysicalBoundaryImmersion.column_continuous (A:=A) (o:=o) (f:=f) smooth sym pos i p w W
        inter_subset_left (cw.mono inter_subset_right)
    refine d.comp ((chartAt Ang i).continuousOn.mono (fun _ y=>y.1.1)) ?_
    exact fun _ q=>⟨ActualPhysicalBoundaryImmersion.window_contains i p q.1.1 q.2,q.1.2⟩
  have actualSO (p q : X) (y : Y) (hp : f y∈(A.chart p).source) (hq : f y∈(A.chart q).source) :
      let R := A.signedSpinRotation o p q (A.chart p (f y)); R.transpose*R=1 ∧ R.det=1 := by
    let x := f y
    have pt := (A.chart p).map_source hp
    have qt := (A.chart q).map_source hq
    have E := A.signed_rotation_reads_true_overlap o hp hq
        (unit p _ pt) (unit q _ qt) (sym p _ pt) (sym q _ qt) (pos p _ pt) (pos q _ qt)
    dsimp only [ActualSpatialMetricAtlas.signedSpinRotation]
    rw [A.transition_reads hp]
    exact ⟨E.1,E.2.1⟩
  obtain ⟨B,_,_⟩ :=
    the_same_genuine_angular_columns_and_their_native_metric_normal_produce_actual_old_boundary_spin_frames A o f
      S.U S.open_U (fun x=>⟨x,(S.origin x).property⟩) a b
      (fun i p=>cc i p (S.a i) (S.first_continuous i)) (fun i p=>cc i p (S.b i) (S.second_continuous i))
      (by
        intro i p y hi hp
        obtain ⟨e₁,e₂,e₃,_,_⟩ := S.frame i (chartAt Ang i y) hi.2
        have h (u v : Ang) := ActualPhysicalBoundaryImmersion.written_at (o:=o) smooth unit sym pos i p hi.1 hp u v
        simp only [K,h,ActualPhysicalBoundaryImmersion.gram_eq] at e₁ e₂ e₃
        exact ⟨e₁,e₂,e₃⟩)
      actualSO
      (fun i p q y hi hp hq=>⟨
        ActualPhysicalBoundaryImmersion.receiving_column smooth unit sym pos i p q hi.1 hp hq _,
        ActualPhysicalBoundaryImmersion.receiving_column smooth unit sym pos i p q hi.1 hp hq _⟩)
      S.measuredOverlapCos S.measuredOverlapSin
      (by
        intro i j p y hi hj hp
        obtain ⟨_,one,two,_⟩ := S.sameNativeMeasuredTwoFrameOverlap read i j y hi hj
        have linear_add (r s : ℝ) (u v : Ang) :
            V i p (chartAt Ang i y) (r • u+s • v)=
              r • V i p (chartAt Ang i y) u+s • V i p (chartAt Ang i y) v := by
          funext k
          simp [V,ActualPhysicalBoundaryImmersion.column]
        have cv (v : Ang) : V i p (chartAt Ang i y) (actualNativeAngularRechartDerivative j i y v)=
            V j p (chartAt Ang j y) v :=
          ActualPhysicalBoundaryImmersion.angular_column (o:=o) smooth j i p hj.1 hi.1 hp v
        refine ⟨?_,?_⟩
        · change V j p (chartAt Ang j y) (S.physicalA j y)=_
          rw [←cv (S.physicalA j y),one,linear_add]
        · change V j p (chartAt Ang j y) (S.physicalB j y)=_
          rw [←cv (S.physicalB j y),two,linear_add])
      L Lread Lcycle
  exact ⟨B⟩

#print axioms ActualPhysicalBoundaryImmersion.actual_angle_metric_exact_read
#print axioms the_same_genuine_boundary_immersion_of_the_actual_angular_sphere_pulls_back_the_original_metric_and_produces_its_local_boundary_spin
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
