import C30RSeatSpin.OriginalPhysicalTheActualBoundaryCollarColumnsGiveItsStableFrameAcrossEveryOriginalMeasuringChart

/-! The actual annular coordinate on a native collar is only a reference
for its tangent columns. It need not be any selected chart of the old
metric atlas. Its genuine coordinate derivatives, interpreted using the
same old metric and orientation, give the stable boundary frame in every
old measuring chart, with exact compatibility on all true overlaps. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
variable {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}

theorem the_same_genuine_annular_reference_and_its_actual_regular_transition_differentials_pay_the_boundary_frame_in_every_native_old_chart
    (f : C(Z,X)) (e : OpenPartialHomeomorph X SpaceModel)
    (inE : ∀ x,f x∈e.source)
    (smooth : ∀ p,ContDiffOn ℝ ∞ (A.chart p ∘ e.symm) (e.target∩e.symm ⁻¹' (A.chart p).source))
    (inverse : ∀ p,ContDiffOn ℝ ∞ (e ∘ (A.chart p).symm)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' e.source))
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    ∃ L : X→Z→SpinRealMatrix,
      (∀p,ContinuousOn (L p) (f ⁻¹' (A.chart p).source)) ∧
      (∀p x,f x∈(A.chart p).source→(L p x).transpose*L p x=1) ∧
      (∀p x,f x∈(A.chart p).source→(L p x).det=1) ∧
      ∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
        L q x=A.signedSpinRotation o p q (A.chart p (f x))*L p x := by
  let Cp (p : X) (y : SpaceModel) := actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)
  let Jp (p : X) (y : SpaceModel) := actualSpatialJacobian (A.chart p ∘ e.symm) y
  let v (p : X) (x : Z) := Cp p (A.chart p (f x))*Jp p (e (f x))
  have CpC (p : X) : ContinuousOn (Cp p) (A.chart p).target := by
    let O := (A.chart p).target
    let g (y : O) := A.metric p y.val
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
    have sc₀ := (actual_native_spin_frames_smooth O (A.metric p) (A.metricSmooth p) (sym p) (pos p)).1
    have N : Continuous (fun y : O=>actualSpinCoframe (g y)) := by
      apply continuous_matrix
      intro i j
      exact continuousOn_iff_continuous_domRestrict.mp (sc₀ i j).continuousOn
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact D.matrix_mul N
  have yE (p : X) (x : Z) (hp : f x∈(A.chart p).source) :
      e (f x)∈e.target∩e.symm ⁻¹' (A.chart p).source := by
    refine ⟨e.map_source (inE x),?_⟩
    simpa only [mem_preimage,e.left_inv (inE x)] using hp
  have JpC (p : X) : ContinuousOn (Jp p) (e.target∩e.symm ⁻¹' (A.chart p).source) := by
    let O := e.target∩e.symm ⁻¹' (A.chart p).source
    have Oo : IsOpen O := e.symm.continuousOn.isOpen_inter_preimage e.open_target (A.chart p).open_source
    have C := (smooth p).continuousOn_fderiv_of_isOpen Oo (by simp : (1:ℕ∞ω)≤∞)
    have j (i j : Ix3) : ContinuousOn (fun y=>Jp p y i j) O := by
      have t : ContinuousOn (fun y=>(fderiv ℝ (A.chart p ∘ e.symm) y) (endUnitAxis j)) O :=
        C.clm_apply continuousOn_const
      let read : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
      have r : ContinuousOn (fun y=>(fderiv ℝ (A.chart p ∘ e.symm) y (endUnitAxis j)) i) O :=
        read.continuous.comp_continuousOn t
      simpa only [Jp,actualSpatialJacobian,actual_spatial_transfer_axis] using r
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_matrix
    intro i k
    exact continuousOn_iff_continuous_domRestrict.mp (j i k)
  have vc (p : X) : ContinuousOn (v p) (f ⁻¹' (A.chart p).source) := by
    let S := f ⁻¹' (A.chart p).source
    have lc : ContinuousOn (A.chart p ∘ f) S :=
      (A.chart p).continuousOn.comp f.continuous.continuousOn (fun _ hs=>hs)
    have rc : ContinuousOn (e ∘ f) S :=
      e.continuousOn.comp f.continuous.continuousOn (fun x _=>inE x)
    have cp : ContinuousOn (fun x=>Cp p (A.chart p (f x))) S :=
      (CpC p).comp lc (fun x hx=>(A.chart p).map_source hx)
    have jp : ContinuousOn (fun x=>Jp p (e (f x))) S := (JpC p).comp rc (yE p)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp cp).matrix_mul (continuousOn_iff_continuous_domRestrict.mp jp)
  have nondeg (p : X) (x : Z) (hp : f x∈(A.chart p).source) :
      (Jp p (e (f x))).det≠0 := by
    let y := e (f x)
    let a := A.chart p
    let E : SpaceModel→SpaceModel := a ∘ e.symm
    let R : SpaceModel→SpaceModel := e ∘ a.symm
    have ex : f x∈e.source := inE x
    have O : IsOpen (e.target∩e.symm ⁻¹' a.source) :=
      e.symm.continuousOn.isOpen_inter_preimage e.open_target a.open_source
    have T : IsOpen (a.target∩a.symm ⁻¹' e.source) :=
      a.symm.continuousOn.isOpen_inter_preimage a.open_target e.open_source
    have ty : E y∈a.target∩a.symm ⁻¹' e.source := by
      change (a (e.symm (e (f x))))∈_
      rw [e.left_inv ex]
      exact ⟨a.map_source hp,by simpa only [mem_preimage,a.left_inv hp] using ex⟩
    have dE : DifferentiableAt ℝ E y :=
      ((smooth p).contDiffAt (O.mem_nhds (yE p x hp))).differentiableAt (by simp)
    have dR : DifferentiableAt ℝ R (E y) :=
      ((inverse p).contDiffAt (T.mem_nhds ty)).differentiableAt (by simp)
    have idG : R ∘ E=ᶠ[𝓝 y](id : SpaceModel→SpaceModel) := by
      filter_upwards [O.eventually_mem (yE p x hp)] with z hz
      change e (a.symm (a (e.symm z)))=z
      rw [a.left_inv hz.2,e.right_inv hz.1]
    have idD : (fderiv ℝ R (E y)).comp (fderiv ℝ E y)=ContinuousLinearMap.id ℝ SpaceModel :=
      (dR.hasFDerivAt.comp y dE.hasFDerivAt).fderiv.symm.trans
        (idG.fderiv_eq.trans (hasFDerivAt_id y).fderiv)
    have I₃ : actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
      change LinearMap.toMatrix _ _ (LinearMap.id : SpaceModel→ₗ[ℝ]SpaceModel)=1
      exact LinearMap.toMatrix_id _
    have mul : actualSpatialJacobian R (E y)*Jp p y=1 := by
      change actualSpatialTransferMatrix (fderiv ℝ R (E y))*
        actualSpatialTransferMatrix (fderiv ℝ E y)=1
      rw [←actual_spatial_transfer_comp,idD,I₃]
    have D := congrArg Matrix.det mul
    rw [Matrix.det_mul,Matrix.det_one] at D
    intro zero
    rw [zero,mul_zero] at D
    exact zero_ne_one D
  have vdet (p : X) (x : Z) (hx : f x∈(A.chart p).source) : (v p x).det≠0 := by
    let y := A.chart p (f x)
    have yp : y∈(A.chart p).target := (A.chart p).map_source hx
    have hs : o.sign p y≠0 := by
      intro bad
      simpa only [bad,zero_mul,zero_ne_one] using unit p y yp
    have h := (actual_same_metric_oriented_frame_pair _ (unit p y yp) _ (sym p y yp) (pos p y yp)).2.2.2.2.1
    have det : (Cp p y).det≠0 := by
      change (actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)).det≠0
      rw [h]
      exact mul_ne_zero hs (actual_spin_coframe_gram_positive _ (sym p y yp) (pos p y yp)).2.ne' 
    change (Cp p y*Jp p (e (f x))).det≠0
    rw [Matrix.det_mul]
    exact mul_ne_zero det (nondeg p x hx)
  have vcoh (p q : X) (x : Z) (hp : f x∈(A.chart p).source) (hq : f x∈(A.chart q).source) :
      v q x=A.signedSpinRotation o p q (A.chart p (f x))*v p x := by
    let y := e (f x)
    let Ep (t : X) := A.chart t ∘ e.symm
    let P := Cp p (A.chart p (f x))
    let Q := Cp q (A.chart q (f x))
    let T := actualSpatialJacobian (A.transition p q) (A.chart p (f x))
    let R := A.signedSpinRotation o p q (A.chart p (f x))
    have xp : Ep p y=A.chart p (f x) := by simp only [Ep,y,Function.comp_apply,e.left_inv (inE x)]
    have O : IsOpen (e.target∩e.symm ⁻¹' (A.chart p).source) :=
      e.symm.continuousOn.isOpen_inter_preimage e.open_target (A.chart p).open_source
    have germ : (A.transition p q ∘ Ep p)=ᶠ[𝓝 y]Ep q := by
      filter_upwards [O.eventually_mem (yE p x hp)] with w hw
      change A.chart q ((A.chart p).symm (A.chart p (e.symm w)))=A.chart q (e.symm w)
      rw [(A.chart p).left_inv hw.2]
    have dp : DifferentiableAt ℝ (Ep p) y :=
      ((smooth p).contDiffAt (O.mem_nhds (yE p x hp))).differentiableAt (by simp)
    have dq : DifferentiableAt ℝ (A.transition p q) (Ep p y) := by
      rw [xp]
      exact A.transitionDiff p q (f x) ⟨hp,hq⟩
    have j : Jp q y=T*Jp p y := by
      change actualSpatialTransferMatrix (fderiv ℝ (Ep q) y)=
        actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p (f x)))*
          actualSpatialTransferMatrix (fderiv ℝ (Ep p) y)
      rw [←germ.fderiv_eq,(dq.hasFDerivAt.comp y dp.hasFDerivAt).fderiv,xp,actual_spatial_transfer_comp]
    have pt := (A.chart p).map_source hp
    have qt := (A.chart q).map_source hq
    have h := (A.signed_rotation_reads_true_overlap o hp hq
      (unit p _ pt) (unit q _ qt) (sym p _ pt) (sym q _ qt) (pos p _ pt) (pos q _ qt)).2.2
    have rt : Q*T=R*P := by
      dsimp only [R,ActualSpatialMetricAtlas.signedSpinRotation]
      rw [A.transition_reads hp]
      exact h
    change Q*Jp q y=R*(P*Jp p y)
    rw [j,←Matrix.mul_assoc,rt,Matrix.mul_assoc]
  exact the_true_stable_boundary_velocities_in_the_same_original_frames_pay_one_coherent_positive_orthonormal_boundary_frame
    f v vc vdet vcoh unit sym pos

section
variable [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]
variable {Ix : Type*} {Y : Ix→Type*} [∀i,TopologicalSpace (Y i)]

theorem the_actual_marked_boundary_annuli_of_the_same_old_end_roster_supply_the_original_global_spin_atlas_and_uncut_ADM_chart
    (C₀ : ∀i,ActualTopologicalProductCollar X (Y i)) (b : Ix→ℝ)
    (hb : ∀i,(C₀ i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C₀ i).U : Set X) ((C₀ j).U : Set X))) (J : Finset Ix)
    (compact : IsCompact (originalDistinctAngularEndCut C₀ b J))
    (e : J→OpenPartialHomeomorph X SpaceModel)
    (owned : ∀i : J,∀ x : actualDistinctOriginalCutBoundary C₀ b J,
      x.val.val∈(C₀ i.val).U→x.val.val∈(e i).source)
    (smooth : ∀ i p,ContDiffOn ℝ ∞ (A.chart p ∘ (e i).symm)
      ((e i).target∩(e i).symm ⁻¹' (A.chart p).source))
    (inverse : ∀ i p,ContDiffOn ℝ ∞ (e i ∘ (A.chart p).symm)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (e i).source))
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ADMpoint : X) :
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p y,S.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  classical
  let B := actualDistinctOriginalCutBoundary C₀ b J
  let f : C(B,X) := ⟨fun x=>x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
  let U (i : J) : Set B := f ⁻¹' ((C₀ i.val).U : Set X)
  let fᵢ (i : J) : C(U i,X) := ⟨fun x=>f x.val,f.continuous.comp continuous_subtype_val⟩
  have frame (i : J) := the_same_genuine_annular_reference_and_its_actual_regular_transition_differentials_pay_the_boundary_frame_in_every_native_old_chart
    (fᵢ i) (e i) (fun x=>owned i x.val x.property) (smooth i) (inverse i) unit sym pos
  choose L lc orth det glue using frame
  have cover (x : B) : ∃ i : J,x∈U i := by
    obtain ⟨i,hi,xi,_⟩ := x.property
    exact ⟨⟨i,hi⟩,xi⟩
  let pick (x : B) := Classical.choose (cover x)
  have belongs (x : B) : x∈U (pick x) := Classical.choose_spec (cover x)
  let W (p : X) (x : B) := L (pick x) p ⟨x,belongs x⟩
  have written (p : X) (i : J) (x : B) (hx : x∈U i) :
      W p x=L i p ⟨x,hx⟩ := by
    have eq : pick x=i := by
      by_contra ne
      exact Set.disjoint_left.mp (sep (fun h=>ne (Subtype.ext h))) (belongs x) hx
    have h (j : J) (hj : x∈U j) (H : j=i) : L j p ⟨x,hj⟩=L i p ⟨x,hx⟩ := by
      subst j
      rfl
    exact h _ _ eq
  have Wc (p : X) : ContinuousOn (W p) (f ⁻¹' (A.chart p).source) := by
    intro x hx
    let i := pick x
    let T := U i∩f ⁻¹' (A.chart p).source
    let P := (fᵢ i) ⁻¹' (A.chart p).source
    have Top : IsOpen T := ((C₀ i.val).U.isOpen.preimage f.continuous).inter
      ((A.chart p).open_source.preimage f.continuous)
    let g (z : T) : P := ⟨⟨z.val,z.property.1⟩,z.property.2⟩
    have gc : Continuous g := (continuous_subtype_val.subtype_mk _).subtype_mk _
    have r : T.domRestrict (W p)=(P.domRestrict (L i p)) ∘ g :=
      funext (fun z=>written p i z.val z.property.1)
    have c : ContinuousOn (W p) T := continuousOn_iff_continuous_domRestrict.mpr
      (r.symm ▸ ((continuousOn_iff_continuous_domRestrict.mp (lc i p)).comp gc))
    exact ((c x ⟨belongs x,hx⟩).continuousAt (Top.mem_nhds ⟨belongs x,hx⟩)).continuousWithinAt
  exact the_same_real_compact_cut_and_its_unreplaced_stable_boundary_frames_supply_the_original_smooth_marked_spin_lift_and_whole_ADM_frame
    C₀ b hb sep J compact connected unit sym pos diff ADMpoint W Wc
      (fun p x hx=>orth (pick x) p ⟨x,belongs x⟩ hx)
      (fun p x hx=>det (pick x) p ⟨x,belongs x⟩ hx)
      (fun p q x hp hq=>glue (pick x) p q ⟨x,belongs x⟩ hp hq)
end

#print axioms the_actual_marked_boundary_annuli_of_the_same_old_end_roster_supply_the_original_global_spin_atlas_and_uncut_ADM_chart

#print axioms the_same_genuine_annular_reference_and_its_actual_regular_transition_differentials_pay_the_boundary_frame_in_every_native_old_chart
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
