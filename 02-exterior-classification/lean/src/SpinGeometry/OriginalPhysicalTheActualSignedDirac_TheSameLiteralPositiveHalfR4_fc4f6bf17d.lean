import C30RSeatSpin.OriginalPhysicalOneOriginalCutAndTheSameGaussBookProduceTheFullMeasuredSpinDiracDoubleWithoutACopiedField
import C30RSeatSpin.OriginalPhysicalTheLateTrueExhaustionHeightUsesTheSameCylindricalSlabsSpinGradientAndBothPhysicalPairings
import integration_tod3.SpinActualGrowingRimPhysicalLimit

/-! Transport the actual measured end estimates into the genuine
doubled Spin problem. Only the positive physical half carries the
two Gauss currents. The depth and its gradient are the same germs
as in the registered original collar. The same compact core absorbs
the finitely many early slabs, and the negative copies contribute
nothing to a positive-half slab or current price. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology MeasureTheory Tod4 SpinClifford SpinEnd RestHarmonic
open scoped Topology Manifold ContDiff ENNReal BigOperators
noncomputable section
set_option autoImplicit false

variable {X Q I : Type*} [TopologicalSpace X] [TopologicalSpace Q] [Fintype I]
  [ChartedSpace SpaceModel X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X]
  [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [Nonempty Q]

set_option maxHeartbeats 14000000 in
theorem the_actual_signed_dirac_cut_uses_the_same_positive_physical_end_measures_gradients_currents_and_curvature
    (A : ActualSpatialMetricAtlas X) (C : ActualSpatialMetricAtlas Q)
    (F : ActualC30RMarkedSpinLift A) (Fhalf : ActualC30RMarkedSpinLift C)
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (chart : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (gram : ∀p : U,A.metric p.val=C.metric (e p))
    (frame : ∀p : U,F.coframe p.val=Fhalf.coframe (e p))
    (E Z : RestActualSpatialDivergenceField C) (D : ActualSpinEndHeightCover X (Bool×I))
    (O : I→Set Q) (d : I→Q→ℝ) (b : I→ℝ) (bn : ∀i,0≤b i)
    (tail : ∀i x,x∈D.tail (false,i)↔∃h:x∈U,e ⟨x,h⟩∈O i ∧ b i<d i (e ⟨x,h⟩))
    (copy : ∀i,Disjoint U (D.tail (true,i)))
    (profile : ∀i (p:U),p.val∈D.tail (false,i)→
      D.depth (false,i) p.val=actualSpinNativeSmoothCutHeightProfile (b i) (d i (e p)))
    (prices : ∀i,∃ (T V B Emax Zmax Smax : ℝ),0≤V ∧
      (∀s≥T,C.volume {q|q∈O i ∧ d i q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
      ∀q∈O i,T≤d i q→
        let w := Fhalf.nativeScalarGradient q (d i ∘ (C.chart q).symm) (C.chart q q)
        SpinClifford.dot w w≤B ∧ |E.pairing (d i) q|≤Emax ∧ |Z.pairing (d i) q|≤Zmax ∧
          |actualNativeFullScalarCurvature (C.metric q) (C.chart q q)|≤Smax) :
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    ∃ V≥0,
      (∀(i : Bool×I)(n : ℕ),2≤n→
        A.volume {x|x∈U ∧ x∈D.tail i ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V) ∧
      (∀i,∃ T C : ℝ,∀x∈U∩D.tail i,T≤D.height x→
        |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C) ∧
      (∀i,∃ T B : ℝ,∀x∈U∩D.tail i,T≤D.height x→F.physicalScalarGradientLength D.height x≤B) ∧
      (∀i,∃ B≥0,∀ᶠ x in D.markedEndFilter i,∀h:x∈U,
        |E'.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤B ∧
        |Z'.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤B) := by
  classical
  intro E' Z'
  letI : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  choose T V B Emax Zmax Smax Vn vol pt using prices
  let L := fun i=>max (b i+3) (max 2 (T i))
  have bL (i : I) : b i+2<L i :=
    (show b i+2<b i+3 by linarith).trans_le (le_max_left _ _)
  have LT (i : I) : T i≤L i := (le_max_right _ _).trans (le_max_right _ _)
  let W (i : I) : Set X := {x|∃h:x∈U,e ⟨x,h⟩∈O i}
  let u (i : I) (x : X) := if h:x∈U then d i (e ⟨x,h⟩) else 0
  have tailU (i : I) (x : X) (hx:x∈D.tail (false,i)) : x∈U := ((tail i x).mp hx).choose
  have src (i : I) : D.tail (false,i)={x|x∈W i ∧ b i<u i x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,ho,hd⟩:=(tail i x).mp hx
      exact ⟨⟨h,ho⟩,by simpa only [u,dif_pos h] using hd⟩
    · rintro ⟨⟨h,ho⟩,hd⟩
      exact (tail i x).mpr ⟨h,ho,by simpa only [u,dif_pos h] using hd⟩
  have geom (i : I) := the_same_late_physical_dirac_height_has_the_actual_cylindrical_slabs_and_both_original_derivatives_at_every_deep_point
    A F D (false,i) (W i) (u i) (b i) (L i) (bn i) (bL i) (src i)
    (fun x hx=>by simpa only [u,dif_pos (tailU i x hx)] using profile i ⟨x,tailU i x hx⟩ hx)
  have leDepth (k : Bool×I) (x : X) (hx:x∈D.tail k) : D.height x≤D.depth k x := by
    rw [D.height_on_end k hx]
    exact (actual_spin_depth_profile_price _ (D.depthNonnegative k x hx)).2
  have hEq (k : Bool×I) (x : X) (hx:x∈D.tail k) (r : 2≤D.depth k x) :
      D.height x=D.depth k x :=
    (D.height_on_end k hx).trans (actual_spin_depth_profile_far _ r)
  let Bhalf := A.restrictOpen U Uo
  obtain ⟨fw,iv,_,_⟩ := actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C chart
  have ctr (p : U) : A.chart p.val p.val=C.chart (e p) (e p) :=
    (A.restrictOpenChart_apply U Uo p p).symm.trans (fw p p)
  have ai (p : U) (y : SpaceModel) :
      (A.chart p.val).symm y=(e.symm ((C.chart (e p)).symm y)).val := by
    rw [chart p]
    rfl
  have ci (p : U) (y : SpaceModel) :
      ((Bhalf.chart p).symm y).val=(A.chart p.val).symm y := by
    have k : (Bhalf.chart p).symm y=e.symm ((C.chart (e p)).symm y) :=
      e.injective ((iv p y).trans (e.apply_symm_apply _).symm)
    rw [k,ai]
  have priceAt (i : I) (p : U) (inTail : p.val∈D.tail (false,i)) (far : L i≤D.depth (false,i) p.val) :
      F.physicalScalarGradientLength D.height p.val≤Real.sqrt (B i) ∧
      |E'.pairing (D.height ∘ Subtype.val) p|≤Emax i ∧ |Z'.pairing (D.height ∘ Subtype.val) p|≤Zmax i ∧
        |actualNativeFullScalarCurvature (A.metric p.val) (A.chart p.val p.val)|≤Smax i := by
    let q := e p
    obtain ⟨_,depth,_,Hg,_,_⟩:=(geom i).2 p.val inTail far
    have oo : q∈O i := by obtain ⟨r,o,_⟩:=(tail i p.val).mp inTail;exact o
    have eqd : D.depth (false,i) p.val=d i q := by simpa only [q,u,dif_pos p.property] using depth
    have late : T i≤d i q := (LT i).trans (far.trans_eq eqd)
    obtain ⟨g,eB,zB,sB⟩:=pt i q oo late
    let c := A.chart p.val
    let y := c p.val
    have yT : y∈c.target := c.map_source (A.memSource p.val)
    have near : Tendsto c.symm (𝓝 y) (𝓝 p.val) := by
      simpa only [y,c.left_inv (A.memSource p.val)] using (c.continuousAt_symm yT).tendsto
    have uWrite : u i ∘ c.symm=d i ∘ (C.chart q).symm := by
      funext z
      change u i ((A.chart p.val).symm z)=d i ((C.chart q).symm z)
      rw [ai p z]
      simp only [q,u,dif_pos (e.symm ((C.chart (e p)).symm z)).property,e.apply_symm_apply]
    have Hq : (D.height ∘ c.symm)=ᶠ[𝓝 y](d i ∘ (C.chart q).symm) := by
      rw [←uWrite]
      exact near.eventually Hg
    have Hplus : ((D.height ∘ Subtype.val) ∘ (Bhalf.chart p).symm)=ᶠ[𝓝 y](d i ∘ (C.chart q).symm) :=
      Hq.mono (fun z hz=>by
        change D.height (((Bhalf.chart p).symm z).val)=d i ((C.chart q).symm z)
        rw [ci p z]
        exact hz)
    have Df := Hq.fderiv_eq (𝕜:=ℝ)
    have Dp := Hplus.fderiv_eq (𝕜:=ℝ)
    have exactGrad : F.nativeScalarGradient p.val (D.height ∘ c.symm) y=
        Fhalf.nativeScalarGradient q (d i ∘ (C.chart q).symm) (C.chart q q) := by
      unfold ActualC30RMarkedSpinLift.nativeScalarGradient
      rw [Df,frame p,show y=C.chart q q from ctr p]
    have ep : E'.pairing (D.height ∘ Subtype.val) p=E.pairing (d i) q := by
      unfold RestActualSpatialDivergenceField.pairing
      change (fderiv ℝ ((D.height ∘ Subtype.val) ∘ (Bhalf.chart p).symm) (Bhalf.chart p p)) (E.vector q (Bhalf.chart p p))=_
      rw [show Bhalf.chart p p=y from A.restrictOpenChart_apply U Uo p p,Dp,show y=C.chart q q from ctr p]
    have zp : Z'.pairing (D.height ∘ Subtype.val) p=Z.pairing (d i) q := by
      unfold RestActualSpatialDivergenceField.pairing
      change (fderiv ℝ ((D.height ∘ Subtype.val) ∘ (Bhalf.chart p).symm) (Bhalf.chart p p)) (Z.vector q (Bhalf.chart p p))=_
      rw [show Bhalf.chart p p=y from A.restrictOpenChart_apply U Uo p p,Dp,show y=C.chart q q from ctr p]
    refine ⟨?_,?_,?_,?_⟩
    · unfold ActualC30RMarkedSpinLift.physicalScalarGradientLength ActualC30RMarkedSpinLift.actualOwnScalarGradient
      change Real.sqrt (SpinClifford.dot (F.nativeScalarGradient p.val (D.height ∘ c.symm) y)
        (F.nativeScalarGradient p.val (D.height ∘ c.symm) y))≤_
      rw [exactGrad]
      exact Real.sqrt_le_sqrt g
    · rw [ep]
      exact eB
    · rw [zp]
      exact zB
    · rw [gram p,ctr p]
      exact sB
  let Sx (k : Bool×I) (n : ℕ) := {x:X|x∈U ∧ x∈D.tail k ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}
  let Sq (i : I) (n : ℕ) := {q:Q|q∈O i ∧ d i q∈Icc (n:ℝ) ((n:ℝ)+1)}
  have Sm (k : Bool×I) (n : ℕ) : MeasurableSet (Sx k n) :=
    Uo.measurableSet.inter ((D.tailOpen k).measurableSet.inter
      (measurableSet_Icc.preimage D.height_smooth.continuous.measurable))
  have mv := A.actual_open_subatlas_volume_is_restriction_of_same_physical_volume U Uo
  have m₀ := actual_spin_the_literal_original_chart_identification_preserves_exactly_the_whole_old_Gauss_volume Uo e C chart gram
  have exchange (i : I) (n : ℕ) (n₂ : 2≤n) (deep : L i≤(n:ℝ)) :
      (Subtype.val : U→X) ⁻¹' Sx (false,i) n=e ⁻¹' Sq i n := by
    have n₂' : (2:ℝ)≤(n:ℝ) := by exact_mod_cast n₂
    ext p
    constructor
    · intro hx
      change p.val∈U ∧ p.val∈D.tail (false,i) ∧ D.height p.val∈Icc (n:ℝ) ((n:ℝ)+1) at hx
      obtain ⟨_,pt,slab⟩:=hx
      have D2 := n₂'.trans (slab.1.trans (leDepth (false,i) p.val pt))
      rw [hEq (false,i) p.val pt D2] at slab
      have st : p.val∈{x:X|x∈D.tail (false,i) ∧
          D.depth (false,i) x∈Icc (n:ℝ) ((n:ℝ)+1)} := ⟨pt,slab⟩
      rw [(geom i).1 (n:ℝ) deep] at st
      obtain ⟨⟨_,po⟩,rate⟩:=st
      change e p ∈ O i ∧ d i (e p)∈Icc (n:ℝ) ((n:ℝ)+1)
      exact ⟨po,by simpa only [u,dif_pos p.property] using rate⟩
    · intro hx
      change e p∈O i ∧ d i (e p)∈Icc (n:ℝ) ((n:ℝ)+1) at hx
      have rate : u i p.val∈Icc (n:ℝ) ((n:ℝ)+1) := by
        simpa only [u,dif_pos p.property] using hx.2
      have st : p.val∈{x:X|x∈W i ∧ u i x∈Icc (n:ℝ) ((n:ℝ)+1)} :=
        ⟨⟨p.property,hx.1⟩,rate⟩
      rw [←(geom i).1 (n:ℝ) deep] at st
      obtain ⟨pt,slab⟩:=st
      change p.val∈U ∧ p.val∈D.tail (false,i) ∧ D.height p.val∈Icc (n:ℝ) ((n:ℝ)+1)
      exact ⟨p.property,pt,(hEq (false,i) p.val pt (n₂'.trans slab.1)).symm ▸ slab⟩
  have lateVol (i : I) (n : ℕ) (n₂ : 2≤n) (deep : L i≤(n:ℝ)) :
      A.volume (Sx (false,i) n)≤ENNReal.ofReal (V i) := by
    have R := mv.measure_preimage (Sm (false,i) n).nullMeasurableSet
    have sub : Sx (false,i) n⊆U := fun _ h=>h.1
    rw [Measure.restrict_apply (Sm (false,i) n),inter_eq_left.mpr sub,
      exchange i n n₂ deep] at R
    have xm : MeasurableSet (e ⁻¹' Sq i n) := by
      rw [←exchange i n n₂ deep]
      exact (Sm (false,i) n).preimage measurable_subtype_coe
    have qm : MeasurableSet (Sq i n) := by
      convert xm.preimage e.symm.measurable using 1
      ext q
      change q∈Sq i n ↔ e (e.symm q)∈Sq i n
      rw [e.apply_symm_apply]
    rw [m₀.measure_preimage qm.nullMeasurableSet] at R
    rw [←R]
    exact vol i n ((LT i).trans deep)
  let Lbig := 2+∑ i : I,|L i|
  have L₂ : 2≤Lbig := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>abs_nonneg (L i)))
  have Ltop (i : I) : L i≤Lbig := by
    exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _=>abs_nonneg (L j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤2)))
  let K := {x:X|D.height x≤Lbig+1}
  have kc : IsCompact K := by
    change IsCompact {x:X|D.height x≤Lbig+1}
    have r : 2≤Lbig+1 := by linarith only [L₂]
    rw [D.height_actual_sublevel (Lbig+1) r]
    exact D.core _ r
  let Vsum := ∑ i : I,V i
  have VsumN : 0≤Vsum := Finset.sum_nonneg (fun i _=>Vn i)
  let Vbig := max (A.volume K).toReal Vsum
  refine ⟨Vbig,VsumN.trans (le_max_right _ _),?_,?_,?_,?_⟩
  · rintro ⟨k,i⟩ n n₂
    cases k
    · by_cases deep:Lbig≤(n:ℝ)
      · exact (lateVol i n n₂ ((Ltop i).trans deep)).trans
          (ENNReal.ofReal_le_ofReal ((Finset.single_le_sum (fun j _=>Vn j) (Finset.mem_univ i)).trans (le_max_right _ _)))
      · have sub : Sx (false,i) n⊆K := fun _ hx=>hx.2.2.2.trans
          (add_le_add (le_of_not_ge deep) le_rfl)
        refine (measure_mono sub).trans ?_
        have kf : A.volume K≠⊤ := kc.measure_lt_top.ne
        simpa only [ENNReal.ofReal_toReal kf] using (ENNReal.ofReal_le_ofReal (le_max_left (A.volume K).toReal Vsum))
    · have npos : Sx (true,i) n=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact Set.disjoint_left.mp (copy i) hx.1 hx.2.1
      change A.volume (Sx (true,i) n)≤ENNReal.ofReal Vbig
      rw [npos,measure_empty]
      exact zero_le
  · rintro ⟨k,i⟩
    cases k
    · exact ⟨L i,Smax i,fun x hx h=>
        (priceAt i ⟨x,hx.1⟩ hx.2 (h.trans (leDepth (false,i) x hx.2))).2.2.2⟩
    · exact ⟨0,0,fun x hx _=>(Set.disjoint_left.mp (copy i) hx.1 hx.2).elim⟩
  · rintro ⟨k,i⟩
    cases k
    · exact ⟨L i,Real.sqrt (B i),fun x hx h=>
        (priceAt i ⟨x,hx.1⟩ hx.2 (h.trans (leDepth (false,i) x hx.2))).1⟩
    · exact ⟨0,0,fun x hx _=>(Set.disjoint_left.mp (copy i) hx.1 hx.2).elim⟩
  · rintro ⟨k,i⟩
    cases k
    · refine ⟨max |Emax i| |Zmax i|,(abs_nonneg _).trans (le_max_left _ _),?_⟩
      apply (D.eventually_on_same_marked_end (false,i) _).2
      refine ⟨L i,fun x hx hd h=>?_⟩
      obtain ⟨_,Ebound,Zbound,_⟩:=priceAt i ⟨x,h⟩ hx hd
      exact ⟨Ebound.trans ((le_abs_self _).trans (le_max_left _ _)),
        Zbound.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    · refine ⟨0,le_rfl,(D.eventually_on_same_marked_end (true,i) _).2 ⟨0,fun _ hx _ h=>?_⟩⟩
      exact (Set.disjoint_left.mp (copy i) h hx).elim

#print axioms the_actual_signed_dirac_cut_uses_the_same_positive_physical_end_measures_gradients_currents_and_curvature
end
end EMClassification.Tod3.C30RSeatFlux
