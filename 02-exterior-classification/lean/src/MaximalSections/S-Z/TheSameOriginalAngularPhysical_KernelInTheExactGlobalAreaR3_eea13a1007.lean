import C30RTod5TheSameFiniteNativeHilbertPartitionHasTheLiteralOriginalAngularAreaThroughEveryOneOfItsExistingMeasuredReadersR2
import C30RTod5EveryMeasuredTrialSquareSuppliesItsOwnPhysicalHilbertColumnsAndTheSameLocalizedRellichBudgetR3
import C30RTod5TheExactOriginalAreaPushOfEachNativeSquareReturnsEveryPhysicalCutoffPairingWithoutNewWeightsR2
import C30RTod5TheExactTwoColumnEnergiesAndNativeStrongReturnsProduceAUnitWeakSolutionOnTheOriginalFiniteAngularBookR3

namespace EMClassification.Tod4
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,LabelPlane)
local notation "ν" => actualNHScreenSquareMeasure 0 0

variable {Y T:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
local notation "E₀" => (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))
local notation "d" => (fun (u:Ω→ℝ) (z:Ω)=>(fderiv ℝ u z (1,0),fderiv ℝ u z (0,1)))

/-- All estimates for extracting the weak solution are paid by the
native area and the reconstructed finite partition of this very angle.
The adjoint test family is merely a continuous linear reading of the
one intrinsic pairing; no solution, positive test, or compactness
hypothesis is introduced. -/
theorem c30rTod5_the_actual_finite_measured_angular_atlas_solves_every_true_adjoint_test_reading_its_one_physical_pairing
    (B:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)[IsFiniteMeasure μ][μ.IsOpenPosMeasure]
    (measure:∀i,μ.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source)
    (pos:∀i z,z∈(B.chart i).target→0<B.realDensity i z)
    (fw:∀i,ContMDiffOn I₂ IE ∞ (B.chart i) (B.chart i).source)
    (bk:∀i,ContMDiffOn IE I₂ ∞ (B.chart i).symm (B.chart i).target)
    (pair:E₀→E₀→Y→ℝ)(pairC:∀u v,Continuous (pair u v))
    (physics:∀i (S:C30RTod5MeasuredTrialSquare B μ i),∃a b c h k:Ω→ℝ,
      ContinuousOn a S.e.target ∧ ContinuousOn b S.e.target ∧ ContinuousOn c S.e.target ∧
      ContinuousOn h S.e.target ∧ ContinuousOn k S.e.target ∧
      (∀z∈S.e.target,∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair (a z) (b z) (c z) v v) ∧
      (∀ u v:E₀,∀ z∈S.e.target,
        c30rTod5ActualScreenDualPair (a z) (b z) (c z) (d (u.val∘S.e.symm) z) (d (v.val∘S.e.symm) z)+
        c30rTod5ActualScreenDualPair (a z) (b z) (c z) (u.val (S.e.symm z) • (h z,k z)) (d (v.val∘S.e.symm) z)
        =pair u v (S.e.symm z)))
    (w:T→E₀)(test:T→Lp ℝ 2 μ→L[ℝ]ℝ)
    (tests:∀u t,test t (c30rTod5ActualMeasuredAngularTrialMap μ u)=∫x,pair u (w t) x ∂μ) :
    ∃ v:Lp ℝ 2 μ,‖v‖=1 ∧ ∀t,test t v=0 := by
  classical
  obtain ⟨N,S,χ,loc,χp,unit,locRead,locBound,patch⟩:=
    c30rTod5_the_actual_measured_angle_family_has_a_finite_native_square_partition_with_its_own_original_L2_reconstruction
      B μ measure pos fw bk
  let I:=↥N
  let E:=C30RTod5ActualMeasuredAngularTrial μ
  let J:=c30rTod5ActualMeasuredAngularTrialMap μ
  obtain ⟨A,R,one,Aread,Rs,RA,oneNZ,oneR⟩:=
    c30rTod5_the_original_compact_measured_angle_pays_the_true_L2_smooth_trial_space_and_its_actual_constant_one μ
  have eq(u:E):J (R u)=A u:=by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (R u).val).trans (RA u).symm
  have square(i:I):∃ (G₀ G₁ K₀ K₁:E₀→ₗ[ℝ]Lp ℝ 2 ν) (C₀ C₁ P L:ℝ) (f:E₀→Ω→ℝ),
      0≤C₀ ∧ 0≤C₁ ∧ 0≤P ∧ 0≤L ∧
      (∀u,ContDiff ℝ ∞ (f u) ∧ ∀z∈(S i).e.target,f u z=χ i ((S i).e.symm z)*u.val ((S i).e.symm z)) ∧
      (∀u,‖K₀ u‖≤C₀*‖J u‖∧‖K₁ u‖≤C₁*‖J u‖) ∧
      (∀u,(∀y,u.val y=1)→G₀ u=0∧G₁ u=0) ∧
      (∀u,(∫ z,(fderiv ℝ (f u) z (1,0))^2 ∂ν)+(∫ z,(fderiv ℝ (f u) z (0,1))^2 ∂ν)≤
       P*(‖G₀ u‖^2+‖G₁ u‖^2)+L*‖J u‖^2) ∧
      ∀u v,inner ℝ (G₀ u+K₀ u) (G₀ v)+inner ℝ (G₁ u+K₁ u) (G₁ v)=∫x,χ i x*pair u v x ∂μ:=by
    obtain ⟨a,b,c,h,k,ac,bc,cc,hc,kc,ab,pr⟩:=physics i.val (S i)
    obtain ⟨_,ρc,_,rd⟩:=c30rTod5_the_actual_trial_square_reads_the_original_measured_area_through_its_own_chart_and_density
      B μ i.val (S i) measure (pos i.val)
    obtain ⟨G₀,G₁,K₀,K₁,C₀,C₁,P,L,f,p₀,p₁,pP,pL,fs,ks,gz,fd,pe⟩:=
      c30rTod5_one_finite_native_trial_square_supplies_the_exact_physical_Hilbert_columns_and_localized_derivative_bound
       B μ i.val (S i) (χ i) (χp i).1 (χp i).2.1 (χp i).2.2.1 (χp i).2.2.2.2 ρc
       a b c h k ac bc cc hc kc ab
    refine ⟨G₀,G₁,K₀,K₁,C₀,C₁,P,L,f,p₀,p₁,pP,pL,fs,ks,gz,fd,?_⟩
    have jb:actualNHScreenSquare 0 0⊆(S i).e.target:=by
      intro z Z
      exact (S i).box ⟨⟨Z.1.1.le,by simpa using Z.1.2⟩,⟨Z.2.1.le,by simpa using Z.2.2⟩⟩
    have cs(x:Y)(out:x∉(S i).V):χ i x=0:=by
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      apply out
      rw [(S i).openNative]
      have zz:(S i).e x∈Ioo (0:ℝ) 1×ˢIoo (0:ℝ) 1:=(χp i).2.2.2.1 ⟨x,hx,rfl⟩
      exact ⟨(χp i).2.2.1 hx,⟨⟨zz.1.1,by simpa using zz.1.2.le⟩,⟨zz.2.1,by simpa using zz.2.2.le⟩⟩⟩
    intro u v
    trans ∫ z,(S i).density z*(χ i ((S i).e.symm z)*pair u v ((S i).e.symm z)) ∂ν
    · refine (pe u v).2.trans (integral_congr_ae ?_)
      filter_upwards [ae_restrict_mem (actualNH_screen_square_measurable 0 0)] with z Z
      change χ i ((S i).e.symm z)*(S i).density z*(_+_)=_
      rw [pr u v z (jb Z)]
      ring
    · exact c30rTod5_the_literal_native_area_density_returns_the_same_cutoff_pairing_on_the_original_surface
       B μ i.val (S i) rd (χ i) (pair u v) (χp i).1.continuous.measurable (pairC u v).measurable cs
  choose G₀ G₁ K₀ K₁ C₀ C₁ P L f p₀ p₁ pP pL fs ks gz fd pe using square
  let R':E→ₗ[ℝ]E₀:=R.toLinearMap
  let w':T→E:=R.symm∘w
  have wr(t:T):R (w' t)=w t:=R.apply_symm_apply _
  have tr(u:E)(t:T):test t (A u)=∑i:I,
      (inner ℝ ((G₀ i).comp R' u+(K₀ i).comp R' u) ((G₀ i).comp R' (w' t))+
       inner ℝ ((G₁ i).comp R' u+(K₁ i).comp R' u) ((G₁ i).comp R' (w' t))) :=by
    change _=∑i:I,(inner ℝ (G₀ i (R u)+K₀ i (R u)) (G₀ i (R (w' t)))+
      inner ℝ (G₁ i (R u)+K₁ i (R u)) (G₁ i (R (w' t))))
    simp_rw [wr,pe]
    rw [←eq u,tests]
    have hI(i:I):Integrable (fun x=>χ i x*pair (R u) (w t) x) μ:=
      ((χp i).1.continuous.mul (pairC (R u) (w t))).integrable_of_hasCompactSupport isClosed_closure.isCompact
    symm
    calc
      _=(∫x,∑i:I,χ i x*pair (R u) (w t) x ∂μ):=
        (integral_finset_sum Finset.univ (f:=fun i x=>χ i x*pair (R u) (w t) x) (fun i _=>hI i)).symm
      _=_:=by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        change (∑i:I,χ i x*pair (R u) (w t) x)=pair (R u) (w t) x
        rw [←Finset.sum_mul,unit,one_mul]
  have repr(i:I)(u:E): (loc i (A u):Ω→ℝ)=ᵐ[ν] f i (R u):=by
    have bp:Measure.QuasiMeasurePreserving (S i).back ν μ:=
      ⟨(S i).bm,(S i).bPreserve.absolutelyContinuous.trans
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)⟩
    filter_upwards [locRead i (A u),bp.ae_eq_comp (RA u),ae_restrict_mem (actualNH_screen_square_measurable 0 0)] with z Z Y' Js
    have jZ:(S i).e.target z:=(S i).box
       ⟨⟨Js.1.1.le,by simpa using Js.1.2⟩,⟨Js.2.1.le,by simpa using Js.2.2⟩⟩
    change (A u) ((S i).back z)=(R u).val ((S i).back z) at Y'
    rw [Z,Y',(S i).bRead _ jZ,(fs i (R u)).2 _ jZ]
  refine c30rTod5_the_actual_two_column_angular_energies_and_measured_native_returns_give_a_unit_weak_solution
    μ A (fun i=>(G₀ i).comp R') (fun i=>(G₁ i).comp R') (fun i=>(K₀ i).comp R') (fun i=>(K₁ i).comp R')
    C₀ C₁ p₀ p₁ ?_ ?_ one oneNZ (fun i=>(gz i (R one) oneR).1) (fun i=>(gz i (R one) oneR).2)
    w' test tr (fun i u=>loc i (A u)) (fun i=>(S i).restore) (fun u=>patch (A u))
    (fun i=>‖(S i).localize‖) P L ?_ pP pL (fun i u=>f i (R u))
    (fun i u=>(fs i (R u)).1) repr ?_
  · intro i u
    simpa only [LinearMap.comp_apply,R',LinearEquiv.coe_coe,eq,A.norm_map] using (ks i (R u)).1
  · intro i u
    simpa only [LinearMap.comp_apply,R',LinearEquiv.coe_coe,eq,A.norm_map] using (ks i (R u)).2
  · intro i u
    simpa only [A.norm_map] using locBound i (A u)
  · intro i u
    simpa only [LinearMap.comp_apply,R',LinearEquiv.coe_coe,eq,A.norm_map] using fd i (R u)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_finite_measured_angular_atlas_solves_every_true_adjoint_test_reading_its_one_physical_pairing