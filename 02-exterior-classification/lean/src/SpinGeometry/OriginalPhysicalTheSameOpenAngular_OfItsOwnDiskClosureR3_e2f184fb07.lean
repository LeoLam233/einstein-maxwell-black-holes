import C30RSeatSpin.OriginalPhysicalTheWholeClosedAngularStripHomeomorphismKeepsItsOriginalVerticalInterpolation

/-! The convex polygon model of one true open face cell matches both its
whole interior and its whole boundary.  The original open set is regular
open in its planar coordinates; the disk is its actual closure. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => ℝ×ℝ
theorem the_same_open_angular_band_matches_exactly_the_interior_and_boundary_of_its_original_compact_polygon
    (a b : ℝ) (ab : a<b) (lo hi : C(Icc a b,ℝ))
    (ordered : ∀t,lo t≤hi t) (gap : ∀t : Icc a b,t.val∈Ioo a b→lo t<hi t) :
    let U := originalActualOpenVerticalBand a b lo hi
    IsOpen U ∧ IsPreconnected U ∧ U.Nonempty ∧ interior (closure U)=U ∧
      ∃ L R : Bool, let K := originalActualConvexVerticalPolygon a b L R
      IsCompact K ∧ Convex ℝ K ∧
      ∃ e : K ≃ₜ closure U,
        (∀z : K,(e z).val.1=z.val.1) ∧
        (∀z : K,z.val∈interior K ↔ (e z).val∈U) ∧
        (∀z : K,z.val∈frontier K ↔ (e z).val∈frontier U) := by
  intro U
  let J := Icc a b
  let clip (t : ℝ) : J := ⟨max a (min b t),le_max_left _ _,max_le ab.le (min_le_left _ _)⟩
  have clipC : Continuous clip :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have own (t : J) : clip t.val=t := by
    apply Subtype.ext
    change max a (min b t.val)=t.val
    rw [min_eq_right t.property.2,max_eq_right t.property.1]
  let L (t : ℝ) := lo (clip t)
  let H (t : ℝ) := hi (clip t)
  have LC : Continuous L := lo.continuous.comp clipC
  have HC : Continuous H := hi.continuous.comp clipC
  have openBand : U=(Prod.fst ⁻¹' Ioo a b)∩({z : E | L z.1<z.2}∩{z : E | z.2<H z.1}) := by
    ext z
    constructor
    · rintro ⟨h,hl,hh⟩
      change z.1∈Ioo a b ∧ L z.1<z.2 ∧ z.2<H z.1
      refine ⟨h,?_⟩
      change lo (clip z.1)<z.2 ∧ z.2<hi (clip z.1)
      rw [own (⟨z.1,Ioo_subset_Icc_self h⟩ : J)]
      exact ⟨hl,hh⟩
    · rintro ⟨h,hl,hh⟩
      refine ⟨h,?_⟩
      have hl' : lo (clip z.1)<z.2 := hl
      have hh' : z.2<hi (clip z.1) := hh
      rw [own (⟨z.1,Ioo_subset_Icc_self h⟩ : J)] at hl' hh'
      exact ⟨hl',hh'⟩
  have openU : IsOpen U := openBand.symm ▸ (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (LC.comp continuous_fst) continuous_snd).inter
     (isOpen_lt continuous_snd (HC.comp continuous_fst)))
  let m (z : E) := (z.1,L z.1+z.2*(H z.1-L z.1))
  have mc : Continuous m := continuous_fst.prodMk
    ((LC.comp continuous_fst).add (continuous_snd.mul ((HC.sub LC).comp continuous_fst)))
  let Q := Ioo a b ×ˢ Ioo (0:ℝ) 1
  let Qc := Icc a b ×ˢ Icc (0:ℝ) 1
  have Qexact : m '' Q=U := by
    ext z
    rw [openBand]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have B : 0<H t.1-L t.1 := by
        change 0<hi (clip t.1)-lo (clip t.1)
        rw [own (⟨t.1,Ioo_subset_Icc_self ht.1⟩ : J)]
        exact sub_pos.mpr (gap _ ht.1)
      refine ⟨ht.1,?_⟩
      change L t.1<L t.1+t.2*(H t.1-L t.1) ∧ L t.1+t.2*(H t.1-L t.1)<H t.1
      have first := mul_pos ht.2.1 B
      have second := mul_lt_mul_of_pos_right ht.2.2 B
      constructor <;> linarith only [first,second]
    · rintro ⟨h,loY,hiY⟩
      have loY' : L z.1<z.2 := loY
      have hiY' : z.2<H z.1 := hiY
      have pos := sub_pos.mpr (loY'.trans hiY')
      let t := (z.2-L z.1)/(H z.1-L z.1)
      have t₀ : 0<t := div_pos (sub_pos.mpr loY') pos
      have t₁ : t<1 := (div_lt_one pos).mpr (sub_lt_sub_right hiY' _)
      refine ⟨(z.1,t),⟨h,t₀,t₁⟩,Prod.ext rfl ?_⟩
      change L z.1+((z.2-L z.1)/(H z.1-L z.1))*(H z.1-L z.1)=z.2
      rw [div_mul_cancel₀ _ pos.ne']
      ring
  have nonempty : U.Nonempty := by
    rw [←Qexact]
    exact ⟨m ((a+b)/2,1/2),⟨((a+b)/2,1/2),⟨⟨by linarith,by linarith⟩,by norm_num,by norm_num⟩,rfl⟩⟩
  have pre : IsPreconnected U := Qexact ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ mc.continuousOn
  have qClosed : closure Q=Qc := by
    change closure (Ioo a b ×ˢ Ioo (0:ℝ) 1)=Icc a b ×ˢ Icc (0:ℝ) 1
    rw [closure_prod_eq,closure_Ioo ab.ne,closure_Ioo zero_ne_one]
  have qcC : IsCompact Qc := isCompact_Icc.prod isCompact_Icc
  have eqClosure : closure U=m '' Qc := by
    apply le_antisymm (closure_minimal (Qexact ▸ image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      (qcC.image mc).isClosed)
    rintro _ ⟨z,hz,rfl⟩
    have sub : Q⊆m ⁻¹' closure U := fun t ht=>subset_closure (Qexact ▸ ⟨t,ht,rfl⟩)
    exact closure_minimal sub (isClosed_closure.preimage mc) (qClosed.symm ▸ hz)
  let S := originalActualClosedVerticalStrip a b lo hi
  let e (z : S) : E := (z.val.1.val,z.val.2)
  have ec : Continuous e :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have images : range e=m '' Qc := by
    ext z
    constructor
    · rintro ⟨⟨⟨x,y⟩,hL,hH⟩,rfl⟩
      have low : L x.val≤y := by change lo (clip x.val)≤y; rwa [own x]
      have high : y≤H x.val := by change y≤hi (clip x.val); rwa [own x]
      by_cases pos : 0<H x.val-L x.val
      · let t := (y-L x.val)/(H x.val-L x.val)
        have t₀ : 0≤t := div_nonneg (sub_nonneg.mpr low) pos.le
        have t₁ : t≤1 := (div_le_one pos).mpr (sub_le_sub_right high _)
        refine ⟨(x.val,t),⟨x.property,t₀,t₁⟩,Prod.ext rfl ?_⟩
        change L x.val+((y-L x.val)/(H x.val-L x.val))*(H x.val-L x.val)=y
        rw [div_mul_cancel₀ _ pos.ne']
        ring
      · have eq : L x.val=y := le_antisymm low
          (high.trans (sub_nonpos.mp (le_of_not_gt pos)))
        refine ⟨(x.val,0),⟨x.property,le_rfl,zero_le_one⟩,Prod.ext rfl ?_⟩
        change L x.val+0*(H x.val-L x.val)=y
        simpa only [zero_mul,add_zero] using eq
    · rintro ⟨z,hz,rfl⟩
      let x : J := ⟨z.1,hz.1⟩
      have hgap : 0≤H z.1-L z.1 := sub_nonneg.mpr (ordered (clip z.1))
      have loM : L z.1≤(m z).2 := le_add_of_nonneg_right (mul_nonneg hz.2.1 hgap)
      have hiM : (m z).2≤H z.1 := by
        have bnd := mul_le_mul_of_nonneg_right hz.2.2 hgap
        change L z.1+z.2*(H z.1-L z.1)≤H z.1
        linarith only [bnd]
      have ident : clip z.1=x := own x
      have low : lo x≤(m z).2 := by
        change lo (clip z.1)≤(m z).2 at loM
        rwa [ident] at loM
      have high : (m z).2≤hi x := by
        change (m z).2≤hi (clip z.1) at hiM
        rwa [ident] at hiM
      exact ⟨⟨(x,(m z).2),low,high⟩,rfl⟩
  have embed : Injective e := by
    intro p q eq
    apply Subtype.ext
    have first : p.val.1.val=q.val.1.val := congrArg (fun z : E=>z.1) eq
    have second : p.val.2=q.val.2 := congrArg (fun z : E=>z.2) eq
    exact Prod.ext (Subtype.ext first) second
  obtain ⟨l,h,_,_,Kc,Kconv,M,read⟩ :=
    the_true_closed_vertical_strip_homeomorphism_preserves_its_actual_vertical_interpolation
      a b ab lo hi ordered gap
  let K := originalActualConvexVerticalPolygon a b l h
  have dest (z : K) : e (M z)∈closure U :=
    eqClosure.symm ▸ images ▸ ⟨M z,rfl⟩
  let map (z : K) : closure U := ⟨e (M z),dest z⟩
  have mapC : Continuous map := (ec.comp M.continuous).subtype_mk _
  have inj : Injective map := fun p q eq=>M.injective (embed (congrArg Subtype.val eq))
  have sur : Surjective map := by
    intro z
    obtain ⟨w,eq⟩ : z.val∈range e := images.symm ▸ eqClosure ▸ z.property
    exact ⟨M.symm w,Subtype.ext (by change e (M (M.symm w))=z.val; rwa [M.apply_symm_apply])⟩
  let F := Equiv.ofBijective map ⟨inj,sur⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  have Fc : Continuous F := mapC
  let w := originalPlanarVerticalModelWidth a b l h
  have wc : Continuous w := by
    change Continuous (fun t : ℝ=>min (if l then t-a else b-a) (if h then b-t else b-a))
    cases l <;> cases h <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have insideK : interior K={z : E | z.1∈Ioo a b ∧ 0<z.2 ∧ z.2<w z.1} :=
    the_interior_of_the_original_closed_planar_strip_is_exactly_its_strict_vertical_band
      a b (fun _=>0) w continuous_const wc
  let C := {z : E | z.1∈Icc a b ∧ L z.1≤z.2 ∧ z.2≤H z.1}
  have Cclosed : IsClosed C := (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (LC.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (HC.comp continuous_fst)))
  have Cside : closure U⊆C := by
    refine closure_minimal ?_ Cclosed
    rw [openBand]
    rintro z ⟨hx,hl,hh⟩
    have lz : L z.1<z.2 := hl
    have hz : z.2<H z.1 := hh
    exact ⟨Ioo_subset_Icc_self hx,lz.le,hz.le⟩
  have regular : interior (closure U)=U := by
    refine le_antisymm ?_ (interior_maximal subset_closure openU)
    have sub : interior (closure U)⊆interior C := interior_mono Cside
    change interior (closure U)⊆interior {z : E | z.1∈Icc a b ∧ L z.1≤z.2 ∧ z.2≤H z.1} at sub
    rw [the_interior_of_the_original_closed_planar_strip_is_exactly_its_strict_vertical_band a b L H LC HC] at sub
    intro z hz
    rw [openBand]
    exact sub hz
  have hor (z : K) : (map z).val.1=z.val.1 := (read z).1
  have ver (z : K) : (map z).val.2=
      L z.val.1+(z.val.2/w z.val.1)*(H z.val.1-L z.val.1) := by
    change (M z).val.2=lo (clip z.val.1)+(z.val.2/w z.val.1)*(hi (clip z.val.1)-lo (clip z.val.1))
    rw [own (⟨z.val.1,z.property.1⟩ : J)]
    exact (read z).2
  have internal (z : K) : z.val∈interior K ↔ (map z).val∈U := by
    let v : E := (map z).val
    change z.val∈interior K ↔ v∈U
    rw [insideK,openBand]
    change (z.val.1∈Ioo a b ∧ 0<z.val.2 ∧ z.val.2<w z.val.1) ↔
      (v.1∈Ioo a b ∧ L v.1<v.2 ∧ v.2<H v.1)
    have xRead : v.1=z.val.1 := hor z
    have yRead : v.2=L z.val.1+(z.val.2/w z.val.1)*(H z.val.1-L z.val.1) := ver z
    rw [xRead,yRead]
    by_cases hx : z.val.1∈Ioo a b
    · have pw : 0<w z.val.1 := by
        change 0<min (if l then z.val.1-a else b-a) (if h then b-z.val.1 else b-a)
        apply lt_min
        · cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> exact sub_pos.mpr (by linarith [hx.1,hx.2])
        · cases h <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> exact sub_pos.mpr (by linarith [hx.1,hx.2])
      have Dpos : 0<H z.val.1-L z.val.1 := by
        change 0<hi (clip z.val.1)-lo (clip z.val.1)
        rw [own (⟨z.val.1,Ioo_subset_Icc_self hx⟩ : J)]
        exact sub_pos.mpr (gap _ hx)
      have scale (u v : ℝ) :
          u<v ↔ u*(H z.val.1-L z.val.1)<v*(H z.val.1-L z.val.1) := by
        constructor
        · exact fun lt=>mul_lt_mul_of_pos_right lt Dpos
        · intro lt
          exact lt_of_not_ge (fun different=>not_lt_of_ge (mul_le_mul_of_nonneg_right different Dpos.le) lt)
      have bottom : 0<z.val.2 ↔ L z.val.1<
          L z.val.1+(z.val.2/w z.val.1)*(H z.val.1-L z.val.1) := by
        calc
          0<z.val.2 ↔ 0<z.val.2/w z.val.1 := by rw [lt_div_iff₀ pw,zero_mul]
          _ ↔ 0*(H z.val.1-L z.val.1)<(z.val.2/w z.val.1)*(H z.val.1-L z.val.1) :=
            scale _ _
          _ ↔ _ := by rw [zero_mul,lt_add_iff_pos_right]
      have top : z.val.2<w z.val.1 ↔
          L z.val.1+(z.val.2/w z.val.1)*(H z.val.1-L z.val.1)<H z.val.1 := by
        calc
          z.val.2<w z.val.1 ↔ z.val.2/w z.val.1<1 := (div_lt_one pw).symm
          _ ↔ (z.val.2/w z.val.1)*(H z.val.1-L z.val.1)<1*(H z.val.1-L z.val.1) :=
            scale _ _
          _ ↔ _ := by
            rw [one_mul]
            constructor <;> intro hh <;> linarith only [hh]
      exact and_congr_right (fun _=>and_congr bottom top)
    · exact iff_of_false (fun t=>hx t.1) (fun t=>hx t.1)
  have bdy (z : K) : z.val∈frontier K ↔ (map z).val∈frontier U := by
    change z.val∈closure K \ interior K ↔ (map z).val∈closure U \ interior U
    rw [Kc.isClosed.closure_eq,openU.interior_eq]
    exact ⟨fun hz=>⟨(map z).property,fun h=>(hz.2 ((internal z).2 h))⟩,
      fun hz=>⟨z.property,fun h=>(hz.2 ((internal z).1 h))⟩⟩
  exact ⟨openU,pre,nonempty,regular,l,h,Kc,Kconv,Fc.homeoOfEquivCompactToT2,hor,internal,bdy⟩

#print axioms the_same_open_angular_band_matches_exactly_the_interior_and_boundary_of_its_original_compact_polygon
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
