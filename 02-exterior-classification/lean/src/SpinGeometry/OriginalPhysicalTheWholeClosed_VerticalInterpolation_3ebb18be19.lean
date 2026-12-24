import C30RSeatSpin.OriginalPhysicalTheOpenTrueVerticalBandHasItsWholeActualPolygonClosureAndStaysInItsSameFaceR2

/-! The straightened compact polygon carries its actual vertical interpolation,
so its two-dimensional interior cannot acquire a slit or lose part of its
own physical open face. A non-strict closed planar band and its strict
interior are distinguished before any angular atlas transfer. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_interior_of_the_original_closed_planar_strip_is_exactly_its_strict_vertical_band
    (a b : ℝ) (l h : ℝ→ℝ) (lc : Continuous l) (hc : Continuous h) :
    interior {z : ℝ×ℝ | z.1∈Icc a b ∧ l z.1≤z.2 ∧ z.2≤h z.1} =
      {z : ℝ×ℝ | z.1∈Ioo a b ∧ l z.1<z.2 ∧ z.2<h z.1} := by
  let F := {z : ℝ×ℝ | z.1∈Icc a b ∧ l z.1≤z.2 ∧ z.2≤h z.1}
  let U := {z : ℝ×ℝ | z.1∈Ioo a b ∧ l z.1<z.2 ∧ z.2<h z.1}
  change interior F=U
  apply le_antisymm
  · intro z hz
    let x (t : ℝ) : ℝ×ℝ := (t,z.2)
    let y (t : ℝ) : ℝ×ℝ := (z.1,t)
    have xo : IsOpen (x ⁻¹' interior F) :=
      isOpen_interior.preimage (continuous_id.prodMk continuous_const)
    have yo : IsOpen (y ⁻¹' interior F) :=
      isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    have aSub : x ⁻¹' interior F⊆Ici a :=
      fun _ ht=>(interior_subset (s:=F) ht).1.1
    have bSub : x ⁻¹' interior F⊆Iic b :=
      fun _ ht=>(interior_subset (s:=F) ht).1.2
    have lSub : y ⁻¹' interior F⊆Ici (l z.1) :=
      fun _ ht=>(interior_subset (s:=F) ht).2.1
    have hSub : y ⁻¹' interior F⊆Iic (h z.1) :=
      fun _ ht=>(interior_subset (s:=F) ht).2.2
    have xi : z.1∈x ⁻¹' interior F := by simpa only [mem_preimage,x,Prod.mk.eta] using hz
    have yi : z.2∈y ⁻¹' interior F := by simpa only [mem_preimage,y,Prod.mk.eta] using hz
    have a' : z.1∈interior (Ici a) := interior_maximal aSub xo xi
    have b' : z.1∈interior (Iic b) := interior_maximal bSub xo xi
    have l' : z.2∈interior (Ici (l z.1)) := interior_maximal lSub yo yi
    have h' : z.2∈interior (Iic (h z.1)) := interior_maximal hSub yo yi
    rw [interior_Ici] at a' l'
    rw [interior_Iic] at b' h'
    exact ⟨⟨a',b'⟩,l',h'⟩
  · have o : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_lt (lc.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd (hc.comp continuous_fst)))
    exact interior_maximal (fun _ ⟨hx,hl,hh⟩=>⟨Ioo_subset_Icc_self hx,hl.le,hh.le⟩) o


private theorem true_vertical_polygon_width_and_geometry
    (a b : ℝ) (ab : a<b) (L R : Bool) :
    let w := originalPlanarVerticalModelWidth a b L R
    Continuous w ∧
    w a=(if L then 0 else b-a) ∧ w b=(if R then 0 else b-a) ∧
    (∀ t∈Ioo a b,0<w t) ∧ (∀ t∈Icc a b,0≤w t ∧ w t≤b-a) ∧
    IsCompact (originalActualConvexVerticalPolygon a b L R) ∧
    Convex ℝ (originalActualConvexVerticalPolygon a b L R) := by
  intro w
  let l (t : ℝ) := if L then t-a else b-a
  let r (t : ℝ) := if R then b-t else b-a
  have wc : Continuous w := by
    change Continuous (fun t=>min (l t) (r t))
    apply Continuous.min
    · unfold l; split_ifs <;> fun_prop
    · unfold r; split_ifs <;> fun_prop
  have wl : w a=(if L then 0 else b-a) := by
    dsimp [w,originalPlanarVerticalModelWidth]
    cases L <;> cases R <;> simp [min_eq_left (sub_nonneg.mpr ab.le)]
  have wr : w b=(if R then 0 else b-a) := by
    dsimp [w,originalPlanarVerticalModelWidth]
    cases L <;> cases R <;> simp [min_eq_right (sub_nonneg.mpr ab.le)]
  have pos (t : ℝ) (ht : t∈Ioo a b) : 0<w t := by
    change 0<min (l t) (r t)
    apply lt_min
    · unfold l; split_ifs <;> linarith [ht.1]
    · unfold r; split_ifs <;> linarith [ht.2]
  have range (t : ℝ) (ht : t∈Icc a b) : 0≤w t ∧ w t≤b-a := by
    change 0≤min (l t) (r t) ∧ min (l t) (r t)≤b-a
    refine ⟨le_min ?_ ?_,(min_le_left _ _).trans ?_⟩
    · unfold l; split_ifs <;> linarith [ht.1]
    · unfold r; split_ifs <;> linarith [ht.2]
    · unfold l; split_ifs <;> linarith [ht.2]
  let K := originalActualConvexVerticalPolygon a b L R
  have closed : IsClosed K := by
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd (wc.comp continuous_fst)))
  have contain : K⊆Icc a b ×ˢ Icc 0 (b-a) :=
    fun z hz=>⟨hz.1,hz.2.1,hz.2.2.trans (range z.1 hz.1).2⟩
  have compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed contain
  refine ⟨wc,wl,wr,pos,range,compact,?_⟩
  intro z hz y hy s t hs ht sum
  change s*z.1+t*y.1∈Icc a b ∧ 0≤s*z.2+t*y.2 ∧
    s*z.2+t*y.2≤min (l (s*z.1+t*y.1)) (r (s*z.1+t*y.1))
  refine ⟨(convex_Icc a b) hz.1 hy.1 hs ht sum,add_nonneg (mul_nonneg hs hz.2.1) (mul_nonneg ht hy.2.1),?_⟩
  have zl : z.2≤l z.1 := hz.2.2.trans (min_le_left _ _)
  have zr : z.2≤r z.1 := hz.2.2.trans (min_le_right _ _)
  have yl : y.2≤l y.1 := hy.2.2.trans (min_le_left _ _)
  have yr : y.2≤r y.1 := hy.2.2.trans (min_le_right _ _)
  have ll : l (s*z.1+t*y.1)=s*l z.1+t*l y.1 := by
    unfold l
    split_ifs
    · linear_combination a * sum
    · linear_combination -(b-a) * sum
  have rr : r (s*z.1+t*y.1)=s*r z.1+t*r y.1 := by
    unfold r
    split_ifs
    · linear_combination -b * sum
    · linear_combination -(b-a) * sum
  exact le_min (ll.symm ▸ add_le_add (mul_le_mul_of_nonneg_left zl hs) (mul_le_mul_of_nonneg_left yl ht))
               (rr.symm ▸ add_le_add (mul_le_mul_of_nonneg_left zr hs) (mul_le_mul_of_nonneg_left yr ht))

theorem the_true_closed_vertical_strip_homeomorphism_preserves_its_actual_vertical_interpolation
    (a b : ℝ) (ab : a<b) (lo hi : C(Icc a b,ℝ))
    (ordered : ∀t,lo t≤hi t) (openGap : ∀t : Icc a b,t.val∈Ioo a b→lo t<hi t) :
    let a₀ : Icc a b := ⟨a,le_rfl,ab.le⟩
    let b₀ : Icc a b := ⟨b,ab.le,le_rfl⟩
    ∃ L R : Bool,(L=true↔lo a₀=hi a₀) ∧ (R=true↔lo b₀=hi b₀) ∧
      let K := originalActualConvexVerticalPolygon a b L R
      IsCompact K ∧ Convex ℝ K ∧
      ∃ e : K ≃ₜ (originalActualClosedVerticalStrip a b lo hi),
        ∀ z : K,
          (e z).val.1.val=z.val.1 ∧
          (e z).val.2=
            lo ⟨z.val.1,z.property.1⟩+
              z.val.2/(originalPlanarVerticalModelWidth a b L R z.val.1)*
                (hi ⟨z.val.1,z.property.1⟩-lo ⟨z.val.1,z.property.1⟩) := by
  classical
  intro a₀ b₀
  let J := Icc a b
  let L : Bool := decide (lo a₀=hi a₀)
  let R : Bool := decide (lo b₀=hi b₀)
  obtain ⟨wc,wa,wb,wp,wr,Kc,Kconv⟩ := true_vertical_polygon_width_and_geometry a b ab L R
  let w := originalPlanarVerticalModelWidth a b L R
  let K := originalActualConvexVerticalPolygon a b L R
  let S := originalActualClosedVerticalStrip a b lo hi
  have pins (u : J) : w u.val=0↔lo u=hi u := by
    by_cases ha : u.val=a
    · have ua : u=a₀ := Subtype.ext ha
      subst u
      change originalPlanarVerticalModelWidth a b L R a=0↔lo a₀=hi a₀
      rw [wa]
      by_cases hz : lo a₀=hi a₀ <;> simp [L,hz,(sub_pos.mpr ab).ne']
    by_cases hb : u.val=b
    · have ub : u=b₀ := Subtype.ext hb
      subst u
      change originalPlanarVerticalModelWidth a b L R b=0↔lo b₀=hi b₀
      rw [wb]
      by_cases hz : lo b₀=hi b₀ <;> simp [R,hz,(sub_pos.mpr ab).ne']
    have hu : u.val∈Ioo a b := ⟨lt_of_le_of_ne u.property.1 (Ne.symm ha),lt_of_le_of_ne u.property.2 hb⟩
    exact iff_of_false (wp u.val hu).ne' (openGap u hu).ne
  let t (z : K) : J := ⟨z.val.1,z.property.1⟩
  let q (z : K) := z.val.2/w z.val.1
  have tc : Continuous t := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have ww : ∀u : J,0≤w u.val := fun u=>(wr u.val u.property).1
  have qRange (z : K) : q z∈Icc (0:ℝ) 1 := by
    have p := ww (t z)
    refine ⟨div_nonneg z.property.2.1 p,?_⟩
    by_cases zp : 0<w z.val.1
    · exact (div_le_one zp).mpr z.property.2.2
    · have hz : w z.val.1=0 := le_antisymm (le_of_not_gt zp) p
      simp [q,hz]
  let value (z : K) := lo (t z)+q z*(hi (t z)-lo (t z))
  have lval (z : K) : lo (t z)≤value z :=
    le_add_of_nonneg_right (mul_nonneg (qRange z).1 (sub_nonneg.mpr (ordered (t z))))
  have hval (z : K) : value z≤hi (t z) := by
    have h := mul_le_mul_of_nonneg_right (qRange z).2 (sub_nonneg.mpr (ordered (t z)))
    dsimp [value]
    linarith only [h]
  have vC : Continuous value := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have lc := (lo.continuous.comp tc).continuousAt (x:=z)
    have hc := (hi.continuous.comp tc).continuousAt (x:=z)
    by_cases wz : w z.val.1=0
    · have eq : lo (t z)=hi (t z) := (pins _).mp wz
      have vZ : value z=lo (t z) := le_antisymm (eq.symm ▸ hval z) (lval z)
      have l : Tendsto (lo ∘ t) (𝓝 z) (𝓝 (value z)) := by rw [vZ]; exact lc
      have h : Tendsto (hi ∘ t) (𝓝 z) (𝓝 (value z)) := by rw [vZ,eq]; exact hc
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l h (Eventually.of_forall lval) (Eventually.of_forall hval)
    · have qc : ContinuousAt q z :=
        (continuous_snd.comp continuous_subtype_val).continuousAt.div
          ((wc.comp (continuous_fst.comp continuous_subtype_val)).continuousAt) wz
      exact lc.add (qc.mul (hc.sub lc))
  let f (z : K) : S := ⟨(t z,value z),lval z,hval z⟩
  have fC : Continuous f := (tc.prodMk vC).subtype_mk _
  have inj : Injective f := by
    intro x y same
    have ep : t x=t y := congrArg (fun z : S=>z.val.1) same
    have ex : x.val.1=y.val.1 := congrArg Subtype.val ep
    have ev : value x=value y := congrArg (fun z : S=>z.val.2) same
    apply Subtype.ext
    apply Prod.ext ex
    by_cases nz : w x.val.1=0
    · have x0 : x.val.2=0 := le_antisymm (nz ▸ x.property.2.2) x.property.2.1
      have ny : w y.val.1=0 := ex ▸ nz
      have y0 : y.val.2=0 := le_antisymm (ny ▸ y.property.2.2) y.property.2.1
      exact x0.trans y0.symm
    · have realGap : hi (t y)-lo (t y)≠0 := by
        intro h
        exact nz ((pins _).2 (ep.symm ▸ (sub_eq_zero.mp h).symm))
      have valueEq : q x*(hi (t y)-lo (t y))=q y*(hi (t y)-lo (t y)) := by
        apply add_left_cancel (a:=lo (t y))
        simpa only [value,ep] using ev
      have eqAlpha := mul_right_cancel₀ realGap valueEq
      have under := congrArg (fun v : ℝ=>v*w y.val.1) eqAlpha
      change (x.val.2/w x.val.1)*w y.val.1=(y.val.2/w y.val.1)*w y.val.1 at under
      rw [ex] at nz
      rw [ex,div_mul_cancel₀ _ nz,div_mul_cancel₀ _ nz] at under
      exact under
  have sur : Surjective f := by
    rintro ⟨⟨u,h⟩,uh,hu⟩
    by_cases pos : 0<w u.val
    · have gap : 0<hi u-lo u := by
        have E : lo u≠hi u := fun h=>pos.ne' ((pins u).2 h)
        exact sub_pos.mpr (lt_of_le_of_ne (ordered u) E)
      let ratio := (h-lo u)/(hi u-lo u)
      have r0 : 0≤ratio := div_nonneg (sub_nonneg.mpr uh) gap.le
      have r1 : ratio≤1 := (div_le_one gap).mpr (sub_le_sub_right hu _)
      let z : K := ⟨(u.val,ratio*w u.val),u.property,mul_nonneg r0 pos.le,
        mul_le_of_le_one_left pos.le r1⟩
      refine ⟨z,Subtype.ext (Prod.ext (Subtype.ext rfl) ?_)⟩
      change lo u+((ratio*w u.val)/w u.val)*(hi u-lo u)=h
      rw [mul_div_cancel_right₀ _ pos.ne',div_mul_cancel₀ _ gap.ne']
      ring
    · have wz : w u.val=0 := le_antisymm (le_of_not_gt pos) (ww u)
      have eq := (pins u).mp wz
      let z : K := ⟨(u.val,0),u.property,le_rfl,ww u⟩
      refine ⟨z,Subtype.ext (Prod.ext (Subtype.ext rfl) ?_)⟩
      change lo u+(0/w u.val)*(hi u-lo u)=h
      simp only [zero_div,zero_mul,add_zero]
      exact le_antisymm uh (eq.symm ▸ hu)
  let Lft := Equiv.ofBijective f ⟨inj,sur⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  have conv : Continuous Lft := fC
  exact ⟨L,R,by simp [L],by simp [R],Kc,Kconv,conv.homeoOfEquivCompactToT2,fun _=>⟨rfl,rfl⟩⟩

#print axioms the_interior_of_the_original_closed_planar_strip_is_exactly_its_strict_vertical_band
#print axioms the_true_closed_vertical_strip_homeomorphism_preserves_its_actual_vertical_interpolation
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
