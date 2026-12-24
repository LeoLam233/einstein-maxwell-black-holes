import TOD4_TOD5_GRAPH_ACTUAL_COMPACT_ORIGINAL_DOC_HAS_ONE_NATIVE_WIDENED_LENGTH_CAP_AND_NO_REVERSE_SIGNED_BRIDGE_R4
import TOD4_STATIONARY_CORE_ACTUAL_COMPACT_TUBE_SEPARATED_SIGNED_FACES_R2
import TOD4_STATIONARY_CORE_ACTUAL_AFFINE_TIME_MOVES_ORIGINAL_NULL_TEMPORALITY_R3
import TOD4_S1_ACTUAL_OLD_CUT_TRUE_COMPACT_NEIGHBORHOOD_WITHIN_OPEN_R3
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_COMPACT_PHYSICAL_FOOTPRINT_PRODUCES_ONE_SMOOTH_FUTURE_OBSERVER_ON_ONE_OPEN_NEIGHBORHOOD
import TOD4_TOD5_S1_ACTUAL_COMPACT_SEPARATED_PATH_SYSTEM_PRODUCES_THE_C30R_LOCAL_TEMPORAL_FUNCTION_WITH_ITS_NATIVE_WINDOWS_R6
import TOD4_S1_ACTUAL_AUXILIARY_METRIC_NATIVE_CONNECTION_AND_RECHART_R2

open Set Filter Function Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The covector of the actual smoothed function in a written
identity-copy chart is strictly positive on the original physical
future causal cone. The smooth observer in the smoothing theorem
only fixes the cone orientation and the auxiliary normalization. -/
private theorem actualGraph_core_written_temporal_margin_reads_its_own_true_physical_covector
    (H : ClassificationInput (M:=M) (S:=S)) (v : M→ℝ) (V : (y : M)→TVec y)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (O : Set M) (Oo : IsOpen O) (VF : ∀ y∈O,FutureTimelike H.g H.timeDirection y (V y))
    (p y : M) (Y : y∈O) (S' : y∈(extChartAt STModel p).source)
    (Vd : MDifferentiableAt STModel RModel v y)
    (price : ∀ u : SpaceTimeModel,
      let z := extChartAt STModel p y
      chartB (H.actualS1AuxiliaryWrittenMetric V p) z u u=1→
      chartB (coordTensor H.g p) z u u≤0→
      chartB (coordTensor H.g p) z u (writtenTime V p z)≤0→
      (1/2:ℝ)≤fderiv ℝ (v∘(extChartAt STModel p).symm) z u) :
    ∀ w : TVec y,FutureCausal H.g H.timeDirection y w→0<actualStationaryRealTangent (mfderiv STModel RModel v y w) := by
  intro w W
  let e := extChartAt STModel p
  let z := e y
  let u := chartForward p y w
  let G := coordTensor H.g p
  have zT : z∈e.target := e.map_source S'
  have Wf : writtenTime H.timeDirection p z=chartForward p y (H.timeDirection y) := by
    change chartForward p (e.symm (e y)) (H.timeDirection (e.symm (e y)))=_
    rw [e.left_inv S']
  have Vf : writtenTime V p z=chartForward p y (V y) := by
    change chartForward p (e.symm (e y)) (V (e.symm (e y)))=_
    rw [e.left_inv S']
  have Cu : ChartCausal G (writtenTime H.timeDirection p) z u := by
    refine ⟨?_,?_⟩
    · exact (H.chartPair p S' w w).trans_le W.1
    · rw [Wf]
      exact (H.chartPair p S' w (H.timeDirection y)).trans_lt W.2
  have CV : ChartTimelike G (writtenTime H.timeDirection p) z (writtenTime V p z) := by
    refine ⟨?_,?_⟩
    · rw [Vf,H.chartPair p S' (V y) (V y)]
      exact (VF y Y).1
    · rw [Vf,Wf,H.chartPair p S' (V y) (H.timeDirection y)]
      exact (VF y Y).2
  have Cone := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction p (Subset.refl e.target)
  have pair := Cone.future_pair zT Cu CV
  obtain ⟨_,_,_,auxPositive,_⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection
    V p O Oo (fun y Y=>(VF y Y).1) VS
  let A := chartB (H.actualS1AuxiliaryWrittenMetric V p) z
  have eO : e.symm z∈O := (show e.symm z=y from e.left_inv S').symm ▸ Y
  have A0 : 0<A u u := auxPositive z ⟨zT,eO⟩ u Cu.nonzero
  let r := Real.sqrt (A u u)
  have r0 : 0<r := Real.sqrt_pos.mpr A0
  let k := r⁻¹
  have k0 : 0<k := inv_pos.mpr r0
  have normed : A (k•u) (k•u)=1 := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    have R : r^2=A u u := Real.sq_sqrt A0.le
    change r⁻¹*(r⁻¹*A u u)=1
    rw [←R]
    field_simp [r0.ne']
  have weak : chartB G z (k•u) (k•u)≤0 := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos k0.le (mul_nonpos_of_nonneg_of_nonpos k0.le Cu.1)
  have orient : chartB G z (k•u) (writtenTime V p z)≤0 := by
    rw [map_smul,smul_apply,smul_eq_mul]
    exact (mul_neg_of_pos_of_neg k0 pair).le
  have h := price (k•u) normed weak orient
  rw [map_smul,smul_eq_mul] at h
  have pos : 0<fderiv ℝ (v∘e.symm) z u := by
    by_contra N
    have n := mul_nonpos_of_nonneg_of_nonpos k0.le (le_of_not_gt N)
    linarith only [h,n]
  have deS : ContMDiffAt STModel STModel ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm (I:=STModel) (x:=p) (n:=∞)).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds zT)
  have de : MDifferentiableAt STModel STModel e.symm z := deS.mdifferentiableAt (by simp)
  have dv : MDifferentiableAt STModel RModel v (e.symm z) := by
    rw [show e.symm z=y from e.left_inv S']; exact Vd
  have pull := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L u) (mfderiv_comp z dv de)
  have goBack : mfderiv STModel STModel e.symm z u= w := chartBackward_forward p y S' w
  rw [mfderiv_eq_fderiv] at pull
  change fderiv ℝ (v∘e.symm) z u =
    (mfderiv STModel RModel v (e.symm z) (mfderiv STModel STModel e.symm z u) : ℝ) at pull
  rw [goBack,show e.symm z=y from e.left_inv S'] at pull
  exact pull ▸ pos

set_option maxHeartbeats 14000000 in
/-- The actual compact orbit tube used by C30R's (time) has its
own ambient temporal function before any averaging or global graph
construction. The upper and lower caps are the actual two stationary
translates, not abstract signs on a reselected tube. -/
theorem ClassificationInput.actualGraph_each_original_compact_stationary_tube_has_its_native_signed_temporal_scalar
    (H : ClassificationInput (M:=M) (S:=S)) (a : SpaceModel) (aR : H.R<‖a‖)
    (K : Set H.outside) (KC : IsCompact K) :
    let Φ := Prod.snd∘H.actualOrbitActionMap
    ∃ R>0,∃ (U : Set M) (v : M→ℝ),IsOpen U ∧
      (∀ x∈K,∀ t∈Icc (-R) R,(Φ (t,x)).val∈U) ∧
      ContMDiffOn STModel RModel ∞ v U∧
      (∀ y∈U,∀ w : TVec y,FutureCausal H.g H.timeDirection y w→0<actualStationaryRealTangent (mfderiv STModel RModel v y w)) ∧
      (∀ x∈K,v ((Φ (-R,x)).val)<0 ∧ 0<v ((Φ (R,x)).val)) := by
  intro Φ
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  obtain ⟨R,R0,KC',_,sep⟩ := H.actualStationary_core_compact_tube_has_separated_signed_faces a aR K KC
  let Γ : Set M := (Subtype.val : H.outside→M) '' (Φ '' (Icc (-R) R ×ˢ K))
  let F := (fun x : H.outside=>(Φ (R,x)).val) '' K
  let P := (fun x : H.outside=>(Φ (-R,x)).val) '' K
  have ΓC : IsCompact Γ := KC'.image continuous_subtype_val
  have ΓD : Γ⊆H.outside := by rintro y ⟨z,_,rfl⟩; exact z.property
  have Φc : Continuous Φ := continuous_snd.comp H.actualOrbitActionMap_continuous
  have stepC (t : ℝ) : Continuous (fun x : H.outside=>(Φ (t,x)).val) :=
    continuous_subtype_val.comp (Φc.comp (continuous_const.prodMk continuous_id))
  have FC : IsCompact F := KC.image (stepC R)
  have PC : IsCompact P := KC.image (stepC (-R))
  have times (x : H.outside) (X : x∈K) (t : ℝ) (T : t∈Icc (-R) R) :
      (Φ (t,x)).val∈Γ := ⟨Φ (t,x),⟨(t,x),⟨T,X⟩,rfl⟩,rfl⟩
  have rr : -R≤R := by linarith only [R0]
  have FΓ : F⊆Γ := by rintro y ⟨x,X,rfl⟩; exact times x X R ⟨rr,le_rfl⟩
  have PΓ : P⊆Γ := by rintro y ⟨x,X,rfl⟩; exact times x X (-R) ⟨le_rfl,rr⟩
  have DF : ∀ f∈F,∀ p∈P,∀ fD : f∈H.outside,∀ pD : p∈H.outside,
      ¬CausalIn H.g H.timeDirection H.outside ⟨f,fD⟩ ⟨p,pD⟩ := by
    rintro _ ⟨x,X,rfl⟩ _ ⟨y,Y,rfl⟩ _ _
    exact sep x X y Y
  have dis : Disjoint F P := Set.disjoint_left.mpr fun y f p=>
    DF y f y p (ΓD (FΓ f)) (ΓD (PΓ p)) Relation.ReflTransGen.refl
  obtain ⟨L,LC,ΓL,LD⟩ := Tod4.actualS1_same_original_compact_piece_has_ambient_compact_neighborhood
    Γ H.outside ΓC H.actualOutside_isOpen ΓD
  obtain ⟨Z,ZC,ΓZ,ZL⟩ := Tod4.actualS1_same_original_compact_piece_has_ambient_compact_neighborhood
    Γ (interior L) ΓC isOpen_interior ΓL
  obtain ⟨O,V,Oo,LO,VS,VF⟩ := H.actualS1_raw_compact_physical_footprint_has_one_smooth_original_future_observer_on_an_open_room L LC
  obtain ⟨Z',F',P',ε,ε0,B,B0,_zC,ΓZ',zZ,_fc,_pc,ff,pp,_fp,cap,wide⟩ :=
    H.actualGraph_compact_original_doc_tube_keeps_a_native_widened_cap_and_the_same_signed_faces V VS
      L Γ Z F P LC LD ΓC ZC (ZL.trans interior_subset) ΓZ ΓL (fun x X=>VF x (LO X)) FC PC FΓ PΓ dis DF
  let Q := interior Z'
  have QL : Q⊆L := interior_subset.trans (zZ.trans (ZL.trans interior_subset))
  have QO : Q⊆O := QL.trans LO
  let E : OpenPartialHomeomorph M M :=
    { toPartialEquiv :=
        { toFun := id,invFun := id,source := Q,target := Q,
          map_source' := by intro y Y; exact Y,
          map_target' := by intro y Y; exact Y,
          left_inv' := by intro y Y; rfl,
          right_inv' := by intro y Y; rfl }
      open_source := isOpen_interior,open_target := isOpen_interior,
      continuousOn_toFun := continuous_id.continuousOn,continuousOn_invFun := continuous_id.continuousOn }
  obtain ⟨v,J,A,p,U,cover,read,sm,margin,sgnF,sgnP⟩ :=
    H.actualS1_original_compact_thickening_temporal_function_keeps_its_true_native_windows
      V ε ε0 O Oo (fun y Y=>(VF y Y).1) VS (id : M→M) continuous_id Γ Q ΓC ΓZ' QO
      (fun y Y=>⟨E,ΓZ' Y,Subset.refl _,fun _ _=>rfl⟩)
      (interior P') (interior F') P F isOpen_interior isOpen_interior PC FC pp ff PΓ FΓ
      L Z' QL interior_subset (fun y Y=>(VF y (LO Y)).1) B B0 (fun W _=>cap W)
      (fun W c _cC Cs eq f=>by
        have A0 : 0≤W.t W.n := by rw [←W.t0]; exact W.mono (Nat.zero_le W.n)
        have into : MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z' := fun s S=>by
          rw [←eq S]; exact interior_subset (Cs S)
        have f' : W.curve 0∈F' := by
          rw [←eq ⟨le_rfl,A0⟩]
          exact interior_subset f
        intro P0
        apply wide W into f'
        rw [←eq ⟨A0,le_rfl⟩]
        exact interior_subset P0)
  let U₀ := ⋃ i∈J,U i
  have uopen : IsOpen U₀ := isOpen_iUnion fun i=>isOpen_iUnion fun iJ=>(read i iJ).1
  have get (i : Γ) (iJ : i∈J) (q : M) (qU : q∈U i) : (A i).symm q=q := by
    have qS := (read i iJ).2.1 qU
    have Aeq := (read i iJ).2.2.1 qS
    exact ((congrArg (A i).symm Aeq).trans ((A i).left_inv qS))
  have wr (i : Γ) (iJ : i∈J) :
      (A i) '' U i=U i := by
    have e : EqOn (A i) id (U i) := fun q qU=>((read i iJ).2.2.1 ((read i iJ).2.1 qU)).symm
    ext q
    constructor
    · rintro ⟨y,Y,rfl⟩
      rw [e Y]
      exact Y
    · intro Y
      exact ⟨q,Y,e Y⟩
  have sv (i : Γ) (iJ : i∈J) : ContMDiffOn STModel RModel ∞ v (U i) := by
    have sc := sm i iJ
    rw [wr i iJ] at sc
    exact sc.congr (fun q qU=>(congrArg v (get i iJ q qU)).symm)
  refine ⟨R,R0,U₀,v,uopen,fun x X t T=>cover (times x X t T),?_ ,?_ ,?_⟩
  · intro q Q'
    obtain ⟨i,Hj⟩ := mem_iUnion.mp Q'
    obtain ⟨iJ,iU⟩ := mem_iUnion.mp Hj
    exact (((sv i iJ) q iU).contMDiffAt ((read i iJ).1.mem_nhds iU)).contMDiffWithinAt
  · intro q Q'
    obtain ⟨i,Hj⟩ := mem_iUnion.mp Q'
    obtain ⟨iJ,iU⟩ := mem_iUnion.mp Hj
    let e := extChartAt STModel (p i)
    have QE : q∈e.source := (read i iJ).2.2.2.1 iU
    have openI := (read i iJ).1
    have qo : q∈O := QO ((read i iJ).2.2.2.2 iU)
    have D := ((sv i iJ) q iU).contMDiffAt (openI.mem_nhds iU)
    apply actualGraph_core_written_temporal_margin_reads_its_own_true_physical_covector
      H v V VS O Oo VF (p i) q qo QE (D.mdifferentiableAt (by simp))
    intro w
    dsimp only
    intro W₀ W₁ W₂
    have cx : ContinuousAt e.symm (e q) :=
      (continuousOn_extChartAt_symm (p i)).continuousAt ((isOpen_extChartAt_target (p i)).mem_nhds (e.map_source QE))
    have close : ∀ᶠ z in 𝓝 (e q), e.symm z∈U i :=
      cx.tendsto.eventually (show U i∈𝓝 (e.symm (e q)) by rw [e.left_inv QE]; exact openI.mem_nhds iU)
    have eq : (v∘(A i).symm∘e.symm)=ᶠ[𝓝 (e q)] (v∘e.symm) :=
      close.mono (fun z Z=>congrArg v (get i iJ (e.symm z) Z))
    have D' : (1/2:ℝ)≤fderiv ℝ (v∘(A i).symm∘e.symm) (e q) w :=
      margin i iJ q iU w W₀ W₁ W₂
    rw [eq.fderiv_eq] at D'
    exact D'
  · intro x X
    exact ⟨sgnP _ ⟨x,X,rfl⟩,sgnF _ ⟨x,X,rfl⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraph_each_original_compact_stationary_tube_has_its_native_signed_temporal_scalar
