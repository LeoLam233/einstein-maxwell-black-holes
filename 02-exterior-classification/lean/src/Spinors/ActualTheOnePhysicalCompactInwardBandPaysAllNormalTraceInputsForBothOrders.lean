import integration_tod3.SpinActualTheSameLocalPhysicalMaxwellRepresentativesBuildAFiniteFixedInwardRoomFamilyOverTheTrueCompactSeamBand
import integration_tod3.SpinActualTheSameOriginalInwardRoomReadsBothTrueNormalPairingsAndAllThreeNativeSlopePrices
import integration_tod3.SpinActualTheOriginalInwardScalarTracesGlueUniquelyOnTheTrueClosedHalfFromLocalPhysicalRepresentatives
import integration_tod3.SpinActualTheOriginalDiagonalOfOnePhysicalMaxwellBookDeterminesBothCanonicalCurrentsIndependentlyOfFaceRepresentativeChoices
import integration_tod3.SpinActualWrittenScalarSmoothnessFollowsTheSamePhysicalReflectionAndGenuineRestriction
import integration_tod3.RestActualLapseStrictGlobal

/-! The same original inward rooms give all the trace inputs of the
doubled weak laws at once. Glue the values of t, ds(E★), ds(Z) on the
closed physical half, not a Maxwell field on its copy. The signed
coordinate's true derivative and the five local smooth scalar reads
give the three one-sided slope bounds for every test without matching
off-side jets. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 19000000

variable {M Ω : Type*} [TopologicalSpace M] [TopologicalSpace Ω] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (s : M→ℝ)
    (W : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (face : M→SpaceModel) (q : U) :
    actualDoubleSwitchedPairing (A:=A) (actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo W face) s q.val=
      W.pairing (s ∘ Subtype.val) q := by
  let X := A.restrictOpen U Uo
  let j := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo W face
  let φ := s ∘ (Subtype.val : U→M)
  have y := (X.chart q).map_source (X.memSource q)
  have c : (φ ∘ (X.chart q).symm)=ᶠ[𝓝 (X.chart q q)] s ∘ (A.chart q.val).symm := by
    filter_upwards [(X.chart q).open_target.eventually_mem y] with z hz
    exact congrArg s (A.restrictOpenChart_inv_apply U Uo q z hz)
  have yy : X.chart q q=A.chart q.val q.val := A.restrictOpenChart_apply U Uo q q
  change (fderiv ℝ (s ∘ (A.chart q.val).symm) (A.chart q.val q.val)) (j q.val)=
    (fderiv ℝ (φ ∘ (X.chart q).symm) (X.chart q q)) (W.vector q (X.chart q q))
  calc
    _=(fderiv ℝ (s ∘ (A.chart q.val).symm) (A.chart q.val q.val)) (W.vector q (X.chart q q)) :=
      congrArg (fderiv ℝ (s ∘ (A.chart q.val).symm) (A.chart q.val q.val))
        (actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal U Uo W face q)
    _=_ := by rw [c.fderiv_eq,yy]

theorem actual_spin_the_same_physical_compact_band_and_original_two_currents_construct_all_five_continuous_traces_and_three_slope_bounds_for_every_test
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (s t : M→ℝ)
    (ss : restActualSpatialWrittenSmooth A s) (side : U={x | 0<s x})
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (ι : Ω×ℝ→M) :
    let P := (univ : Set Ω)×ˢIcc (0:ℝ) 2
    let K := ι '' P
    ContinuousOn ι P →
    (∀ a r,r∈Icc (0:ℝ) 2→s (ι (a,r))=r) →
    restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (t ∘ Subtype.val) →
    ∀ seeds : ∀ p : K,ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val,
    (∀ p : K,p.val∉U→
      t p.val=0 ∧ (seeds p).t₀ (A.chart p.val p.val)=t p.val ∧
      (fderiv ℝ (s ∘ (A.chart p.val).symm) (A.chart p.val p.val))
        (WithLp.toLp 2 ((seeds p).Z₀ (A.chart p.val p.val)))=0) →
    (∀ q∈P,let p:=ι q
      ∃ (O : Set (Ω×ℝ)) (k : Ω×ℝ→SpaceModel),
        IsOpen O ∧ q∈O ∧ ContinuousOn (A.chart p ∘ ι) O ∧ ContinuousOn k O ∧
        ∀ z∈O,z.2∈Ioo (0:ℝ) 2→ι z∈(A.chart p).source ∧
          HasDerivAt (fun r=>A.chart p (ι (z.1,r))) (k z) z.2) →
    ∃ faceE faceZ : M→SpaceModel,
      let eu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E faceE
      let zu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z faceZ
      let e₀ := actualDoubleSwitchedPairing (A:=A) eu s
      let z₀ := actualDoubleSwitchedPairing (A:=A) zu s
      (∀ y,t (ι (y,0))=0 ∧ z₀ (ι (y,0))=0) ∧
      ContinuousOn t U ∧ ContinuousOn e₀ U ∧ ContinuousOn z₀ U ∧
      ∀ f g : M→ℝ,restActualSpatialWrittenSmooth A f → restActualSpatialWrittenSmooth A g →
        let a := fun y=>(f (ι y))^2
        let b := fun y=>(g (ι y))^2
        (∀ h∈({a,b,t ∘ ι,e₀ ∘ ι,z₀ ∘ ι}:Set (Ω×ℝ→ℝ)),ContinuousOn h P) ∧
        ActualInwardLocalNormalSlopeBound 2 (fun y=>a y-b y) ∧
        ActualInwardLocalNormalSlopeBound 2 (t ∘ ι) ∧ ActualInwardLocalNormalSlopeBound 2 (z₀ ∘ ι) := by
  classical
  intro P K ic read tS seeds face longitudinal
  have inK (q : Ω×ℝ) (hq : q∈P) : ι q∈K := ⟨q,hq,rfl⟩
  have Kcl : K⊆closure U :=
    actual_spin_the_genuine_small_normal_product_reaches_its_original_face_from_strictly_inside_the_same_open_half U s side ι ic read
  let X := A.restrictOpen U Uo
  let eW (p : K) (y : SpaceModel) := WithLp.toLp 2 ((seeds p).E₀ y)
  let zW (p : K) (y : SpaceModel) := WithLp.toLp 2 ((seeds p).Z₀ y)
  let fe := fun x=>if h : x∈K then eW ⟨x,h⟩ (A.chart x x) else 0
  let fz := fun x=>if h : x∈K then zW ⟨x,h⟩ (A.chart x x) else 0
  let eu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E fe
  let zu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z fz
  let e₀ := actualDoubleSwitchedPairing (A:=A) eu s
  let z₀ := actualDoubleSwitchedPairing (A:=A) zu s
  let data (x : M) := (t x,e₀ x,z₀ x)
  let Pₛ (p : K) (v : SpaceModel→SpaceModel) (y : SpaceModel) :=
    (fderiv ℝ (s ∘ (A.chart p.val).symm) y) (v y)
  let book (p : K) (y : SpaceModel) := ((seeds p).t₀ y,Pₛ p (eW p) y,Pₛ p (zW p) y)
  let O (p : K) := (A.chart p.val).source ∩ A.chart p.val ⁻¹' (seeds p).W
  have Oo (p : K) : IsOpen (O p) := (A.chart p.val).continuousOn.isOpen_inter_preimage
    (A.chart p.val).open_source (seeds p).openW
  have here (p : K) : p.val∈O p := ⟨A.memSource p.val,(seeds p).center⟩
  have smoothVector (W : Set SpaceModel) (v : SpaceModel→SpaceModel)
      (r : ∀ i,ContDiffOn ℝ ∞ (fun y=>v y i) W) : ContDiffOn ℝ ∞ v W := by
    rw [show v=(fun y=>∑ i : Ix3,v y i • endUnitAxis i) from funext (fun y=>(sum_smul_endUnitAxis (v y)).symm)]
    exact ContDiffOn.sum (fun i _=>(r i).smul contDiffOn_const)
  have ES (p : K) : ContDiffOn ℝ ∞ (eW p) (seeds p).W :=
    smoothVector _ _ (seeds p).eSmooth
  have ZS (p : K) : ContDiffOn ℝ ∞ (zW p) (seeds p).W :=
    smoothVector _ _ (seeds p).zSmooth
  have priced (p : K) :
      ContDiffOn ℝ ∞ (Pₛ p (eW p)) (seeds p).W ∧ ContDiffOn ℝ ∞ (Pₛ p (zW p)) (seeds p).W ∧
      ∀ x,x∈(A.chart p.val).source→A.chart p.val x∈(seeds p).W→
        (eu x).ofLp=actualNativeSpatialVectorPull (A.transition x p.val) (fun y=>(eW p y).ofLp) (A.chart x x) →
        (zu x).ofLp=actualNativeSpatialVectorPull (A.transition x p.val) (fun y=>(zW p y).ofLp) (A.chart x x) →
        e₀ x=Pₛ p (eW p) (A.chart p.val x) ∧ z₀ x=Pₛ p (zW p) (A.chart p.val x) :=
    actual_spin_the_true_fixed_room_gives_both_smooth_original_normal_pairing_representatives_without_a_new_scalar_trace
      s ss p.val (seeds p).W (seeds p).openW (seeds p).target eu zu (eW p) (zW p) (ES p) (ZS p)
  have bc (p : K) : ContinuousOn (book p ∘ A.chart p.val) (O p) := by
    have c : ContinuousOn (book p) (seeds p).W :=
      (seeds p).tSmooth.continuousOn.prodMk ((priced p).1.continuousOn.prodMk (priced p).2.1.continuousOn)
    exact c.comp ((A.chart p.val).continuousOn.mono inter_subset_left) (fun _ hx=>hx.2)
  have original (p : K) : EqOn (book p ∘ A.chart p.val) data (U∩O p) := by
    intro x hx
    let q : U := ⟨x,hx.1⟩
    let y := X.chart q q
    have yR : y=A.chart x x := A.restrictOpenChart_apply U Uo q q
    have a : (A.chart x).symm y=x := by rw [yR,(A.chart x).left_inv (A.memSource x)]
    have b : A.transition x p.val y=A.chart p.val x := by
      rw [yR]
      exact A.transition_reads (A.memSource x)
    obtain ⟨T,E₁,Z₁⟩ := (seeds p).samePhysical q y ((X.chart q).map_source (X.memSource q))
      (a.symm ▸ hx.2.1) (b.symm ▸ hx.2.2)
    rw [(X.chart q).left_inv (X.memSource q),b] at T
    have Er' : actualNativeSpatialVectorPull (A.transition x p.val) (fun z=>(eW p z).ofLp) (A.chart x x)=
        (E.vector q y).ofLp := by
      rw [←yR]
      exact E₁
    have Zr' : actualNativeSpatialVectorPull (A.transition x p.val) (fun z=>(zW p z).ofLp) (A.chart x x)=
        (Z.vector q y).ofLp := by
      rw [←yR]
      exact Z₁
    have Er : (eu x).ofLp=(E.vector q y).ofLp := congrArg WithLp.ofLp
      (actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal U Uo E fe q)
    have Zr : (zu x).ofLp=(Z.vector q y).ofLp := congrArg WithLp.ofLp
      (actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal U Uo Z fz q)
    obtain ⟨ee,zz⟩ := (priced p).2.2 x hx.2.1 hx.2.2 (Er.trans Er'.symm) (Zr.trans Zr'.symm)
    exact Prod.ext T (Prod.ext ee.symm zz.symm)
  have own (p : K) : (book p ∘ A.chart p.val) p.val=data p.val := by
    by_cases h : p.val∈U
    · exact original p ⟨h,here p⟩
    · obtain ⟨_,clock,_⟩ := face p h
      have ep : eu p.val=eW p (A.chart p.val p.val) := by
        simp only [eu,actualSpinOriginalDiagonalVectorWithOneSidedFace,dite_eq_right h,fe,dite_eq_left p.property]
      have zp : zu p.val=zW p (A.chart p.val p.val) := by
        simp only [zu,actualSpinOriginalDiagonalVectorWithOneSidedFace,dite_eq_right h,fz,dite_eq_left p.property]
      change ((seeds p).t₀ (A.chart p.val p.val),Pₛ p (eW p) (A.chart p.val p.val),Pₛ p (zW p) (A.chart p.val p.val))=
        (t p.val,e₀ p.val,z₀ p.val)
      rw [clock,show e₀ p.val=Pₛ p (eW p) (A.chart p.val p.val) by
        change fderiv ℝ (s ∘ (A.chart p.val).symm) (A.chart p.val p.val) (eu p.val)=_
        rw [ep],show z₀ p.val=Pₛ p (zW p) (A.chart p.val p.val) by
        change fderiv ℝ (s ∘ (A.chart p.val).symm) (A.chart p.val p.val) (zu p.val)=_
        rw [zp]]
  have closed (p : K) : EqOn (book p ∘ A.chart p.val) data (K∩O p) := by
    intro x hx
    let q : K := ⟨x,hx.1⟩
    refine (actual_spin_two_continuous_native_scalar_representatives_of_the_same_original_open_side_have_the_same_value_at_each_true_boundary_point
      U (O p∩O q) ((Oo p).inter (Oo q)) x (Kcl hx.1) ⟨hx.2,here q⟩
      (book p ∘ A.chart p.val) (book q ∘ A.chart q.val)
      ((bc p).mono inter_subset_left) ((bc q).mono inter_subset_right) ?_).trans (own q)
    intro a ha
    exact (original p ⟨ha.1,ha.2.1⟩).trans (original q ⟨ha.1,ha.2.2⟩).symm
  have dataC : ContinuousOn data K := by
    intro x hx
    let p : K := ⟨x,hx⟩
    have H := ((bc p).continuousAt ((Oo p).mem_nhds (here p))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[K] x≤𝓝 x)
    have ef : (book p ∘ A.chart p.val)=ᶠ[𝓝[K] x]data := by
      filter_upwards [self_mem_nhdsWithin,
        (nhdsWithin_le_nhds : 𝓝[K] x≤𝓝 x) ((Oo p).eventually_mem (here p))] with y hy oy
      exact closed p ⟨hy,oy⟩
    change Tendsto data (𝓝[K] x) (𝓝 (data x))
    rw [←own p]
    exact H.congr' ef
  have interior (W : RestActualSpatialDivergenceField X) (fW : M→SpaceModel) :
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) (actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo W fW) s) U := by
    let φ := s ∘ (Subtype.val : U→M)
    have smoothφ : restActualSpatialWrittenSmooth X φ :=
      ActualSpatialMetricAtlas.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas (A:=A) U Uo s ss
    rw [continuousOn_iff_continuous_domRestrict]
    let j := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo W fW
    change Continuous (fun q : U=>actualDoubleSwitchedPairing (A:=A) j s q.val)
    have eq : (fun q : U=>actualDoubleSwitchedPairing (A:=A) j s q.val)=W.pairing φ :=
      funext (actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo s W fW)
    rw [eq]
    exact W.pairing_continuous φ smoothφ
  refine ⟨fe,fz,?_,?_,interior E fe,interior Z fz,?_⟩
  · intro angle
    have qP : (angle,(0:ℝ))∈P := ⟨mem_univ _,⟨le_rfl,by norm_num⟩⟩
    let p : K := ⟨ι (angle,0),inK _ qP⟩
    have no : p.val∉U := by
      rw [side]
      change ¬0<s (ι (angle,0))
      rw [read angle 0 qP.2]
      exact lt_irrefl _
    have z : Pₛ p (zW p) (A.chart p.val p.val)=0 := (face p no).2.2
    exact ⟨(face p no).1,(congrArg Prod.snd (congrArg Prod.snd (own p))).symm.trans z⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact rest_mass_actual_written_lapse_continuous X _ tS
  · intro f g fs gs a b
    have A₁ := ((rest_mass_actual_written_lapse_continuous A f fs).continuousOn.comp ic (fun _ _=>mem_univ _)).pow 2
    have B₁ := ((rest_mass_actual_written_lapse_continuous A g gs).continuousOn.comp ic (fun _ _=>mem_univ _)).pow 2
    have C₁ : ContinuousOn (data ∘ ι) P := dataC.comp ic (fun _ h=>inK _ h)
    refine ⟨?_,?_⟩
    · intro h hh
      simp only [mem_insert_iff,mem_singleton_iff] at hh
      rcases hh with rfl|rfl|rfl|rfl|rfl
      · exact A₁
      · exact B₁
      · exact C₁.fst
      · exact C₁.snd.fst
      · exact C₁.snd.snd
    · apply actual_spin_one_genuine_local_angular_room_pays_all_three_required_inward_slope_prices_before_taking_a_compact_bound
      intro q qP
      let p : K := ⟨ι q,inK q qP⟩
      obtain ⟨O₀,k,oo,in₀,cs,ks,df⟩ := longitudinal q qP
      let L := A.chart p.val ∘ ι
      let V := O₀∩L ⁻¹'(seeds p).W
      have vo : IsOpen V := cs.isOpen_inter_preimage oo (seeds p).openW
      refine ⟨V,(seeds p).W,L,k,(fun y=>f ((A.chart p.val).symm y)^2),
        (fun y=>g ((A.chart p.val).symm y)^2),(seeds p).t₀,Pₛ p (zW p),
        vo,⟨in₀,(seeds p).center⟩,(seeds p).openW,cs.mono inter_subset_left,ks.mono inter_subset_left,
        (fun _ hz=>hz.2),((fs p.val).mono (seeds p).target).pow 2,((gs p.val).mono (seeds p).target).pow 2,
        (seeds p).tSmooth,(priced p).2.1,?_⟩
      intro y hy ys
      have yP : y∈P := ⟨mem_univ _,⟨ys.1.le,ys.2.le⟩⟩
      have near : ι y∈(A.chart p.val).source := (df y hy.1 ys).1
      have bR := closed p ⟨inK y yP,near,hy.2⟩
      refine ⟨?_,?_,(congrArg Prod.fst bR).symm,
        (congrArg Prod.snd (congrArg Prod.snd bR)).symm,(df y hy.1 ys).2⟩
      · change f (ι y)^2=f ((A.chart p.val).symm (A.chart p.val (ι y)))^2
        rw [(A.chart p.val).left_inv near]
      · change g (ι y)^2=g ((A.chart p.val).symm (A.chart p.val (ι y)))^2
        rw [(A.chart p.val).left_inv near]

#print axioms actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half
#print axioms actual_spin_the_same_physical_compact_band_and_original_two_currents_construct_all_five_continuous_traces_and_three_slope_bounds_for_every_test
end
end EMClassification.Tod3.SpinEnd
