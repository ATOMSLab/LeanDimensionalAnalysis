// Lean compiler output
// Module: DimensionalAnalysis.Dimensions
// Imports: Init DimensionalAnalysis.Basic
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_Pi_single___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_dimension_div___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_mass(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_acceleration___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_mass__density(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_time(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_reynolds__number(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_length___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_acceleration(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_force___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_CommRing_toNonUnitalCommRing___redArg(lean_object*);
LEAN_EXPORT uint8_t l_dimension_length___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(lean_object*);
LEAN_EXPORT lean_object* l_dimension_velocity___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Ring_toAddGroupWithOne___redArg(lean_object*);
lean_object* l_dimension_mul(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(lean_object*);
LEAN_EXPORT lean_object* l_dimension_length___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_amount___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_current(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_energy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_amount(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_reynolds__number___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_temperature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_mass___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_time___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_dynamic__viscocity___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_temperature___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_force(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_area___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_dimension_div(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_current___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_acceleration___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_energy___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_length___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_dynamic__viscocity(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_mass__density___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_luminosity(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_volume(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_length___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_luminosity___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_dimension_mul___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_volume___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_dimension_pow___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_area(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_velocity(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dimension_length(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_dimension_length___redArg___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; uint8_t x_5; 
x_4 = lean_apply_2(x_1, x_2, x_3);
x_5 = lean_unbox(x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_dimension_length___redArg___lam__1(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_inc(x_1);
return x_1;
}
}
LEAN_EXPORT lean_object* l_dimension_length___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
lean_inc_ref(x_1);
x_4 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
x_5 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_4);
x_6 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 2);
lean_inc(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_11);
x_12 = lean_ctor_get(x_2, 1);
lean_inc(x_12);
lean_dec_ref(x_2);
x_13 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__0___boxed), 3, 1);
lean_closure_set(x_13, 0, x_11);
x_14 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__1___boxed), 2, 1);
lean_closure_set(x_14, 0, x_7);
x_15 = l_Pi_single___redArg(x_14, x_13, x_12, x_10, x_3);
lean_dec(x_10);
return x_15;
}
}
LEAN_EXPORT lean_object* l_dimension_length(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_dimension_length___redArg(x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_dimension_length___redArg___lam__0___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
uint8_t x_4; lean_object* x_5; 
x_4 = l_dimension_length___redArg___lam__0(x_1, x_2, x_3);
x_5 = lean_box(x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_dimension_length___redArg___lam__1___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_dimension_length___redArg___lam__1(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_dimension_time___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
lean_inc_ref(x_1);
x_4 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
x_5 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_4);
x_6 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 2);
lean_inc(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_11);
x_12 = lean_ctor_get(x_2, 1);
lean_inc(x_12);
lean_dec_ref(x_2);
x_13 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__0___boxed), 3, 1);
lean_closure_set(x_13, 0, x_11);
x_14 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__1___boxed), 2, 1);
lean_closure_set(x_14, 0, x_7);
x_15 = l_Pi_single___redArg(x_14, x_13, x_12, x_10, x_3);
lean_dec(x_10);
return x_15;
}
}
LEAN_EXPORT lean_object* l_dimension_time(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_dimension_time___redArg(x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_dimension_mass___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
lean_inc_ref(x_1);
x_4 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
x_5 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_4);
x_6 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 2);
lean_inc(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_11);
x_12 = lean_ctor_get(x_2, 1);
lean_inc(x_12);
lean_dec_ref(x_2);
x_13 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__0___boxed), 3, 1);
lean_closure_set(x_13, 0, x_11);
x_14 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__1___boxed), 2, 1);
lean_closure_set(x_14, 0, x_7);
x_15 = l_Pi_single___redArg(x_14, x_13, x_12, x_10, x_3);
lean_dec(x_10);
return x_15;
}
}
LEAN_EXPORT lean_object* l_dimension_mass(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_dimension_mass___redArg(x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_dimension_amount___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
lean_inc_ref(x_1);
x_4 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
x_5 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_4);
x_6 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 2);
lean_inc(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_11);
x_12 = lean_ctor_get(x_2, 1);
lean_inc(x_12);
lean_dec_ref(x_2);
x_13 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__0___boxed), 3, 1);
lean_closure_set(x_13, 0, x_11);
x_14 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__1___boxed), 2, 1);
lean_closure_set(x_14, 0, x_7);
x_15 = l_Pi_single___redArg(x_14, x_13, x_12, x_10, x_3);
lean_dec(x_10);
return x_15;
}
}
LEAN_EXPORT lean_object* l_dimension_amount(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_dimension_amount___redArg(x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_dimension_current___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
lean_inc_ref(x_1);
x_4 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
x_5 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_4);
x_6 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 2);
lean_inc(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_11);
x_12 = lean_ctor_get(x_2, 1);
lean_inc(x_12);
lean_dec_ref(x_2);
x_13 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__0___boxed), 3, 1);
lean_closure_set(x_13, 0, x_11);
x_14 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__1___boxed), 2, 1);
lean_closure_set(x_14, 0, x_7);
x_15 = l_Pi_single___redArg(x_14, x_13, x_12, x_10, x_3);
lean_dec(x_10);
return x_15;
}
}
LEAN_EXPORT lean_object* l_dimension_current(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_dimension_current___redArg(x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_dimension_temperature___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
lean_inc_ref(x_1);
x_4 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
x_5 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_4);
x_6 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 2);
lean_inc(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_11);
x_12 = lean_ctor_get(x_2, 1);
lean_inc(x_12);
lean_dec_ref(x_2);
x_13 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__0___boxed), 3, 1);
lean_closure_set(x_13, 0, x_11);
x_14 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__1___boxed), 2, 1);
lean_closure_set(x_14, 0, x_7);
x_15 = l_Pi_single___redArg(x_14, x_13, x_12, x_10, x_3);
lean_dec(x_10);
return x_15;
}
}
LEAN_EXPORT lean_object* l_dimension_temperature(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_dimension_temperature___redArg(x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_dimension_luminosity___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
lean_inc_ref(x_1);
x_4 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
x_5 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_4);
x_6 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 2);
lean_inc(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_11);
x_12 = lean_ctor_get(x_2, 1);
lean_inc(x_12);
lean_dec_ref(x_2);
x_13 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__0___boxed), 3, 1);
lean_closure_set(x_13, 0, x_11);
x_14 = lean_alloc_closure((void*)(l_dimension_length___redArg___lam__1___boxed), 2, 1);
lean_closure_set(x_14, 0, x_7);
x_15 = l_Pi_single___redArg(x_14, x_13, x_12, x_10, x_3);
lean_dec(x_10);
return x_15;
}
}
LEAN_EXPORT lean_object* l_dimension_luminosity(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_dimension_luminosity___redArg(x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_dimension_area___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; 
lean_inc_ref(x_1);
x_4 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_5 = lean_ctor_get(x_4, 1);
lean_inc_ref(x_5);
lean_dec_ref(x_4);
x_6 = lean_ctor_get(x_5, 1);
lean_inc_ref(x_6);
lean_dec_ref(x_5);
x_7 = lean_ctor_get(x_6, 2);
lean_inc_ref(x_7);
lean_dec_ref(x_6);
x_8 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_1);
lean_closure_set(x_8, 3, x_2);
x_9 = lean_unsigned_to_nat(2u);
x_10 = l_dimension_pow___redArg(x_7, x_8, x_9, x_3);
return x_10;
}
}
LEAN_EXPORT lean_object* l_dimension_area(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
lean_inc_ref(x_3);
x_6 = l_Ring_toAddGroupWithOne___redArg(x_3);
x_7 = lean_ctor_get(x_6, 1);
lean_inc_ref(x_7);
lean_dec_ref(x_6);
x_8 = lean_ctor_get(x_7, 1);
lean_inc_ref(x_8);
lean_dec_ref(x_7);
x_9 = lean_ctor_get(x_8, 2);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, x_3);
lean_closure_set(x_10, 3, x_4);
x_11 = lean_unsigned_to_nat(2u);
x_12 = l_dimension_pow___redArg(x_9, x_10, x_11, x_5);
return x_12;
}
}
LEAN_EXPORT lean_object* l_dimension_volume___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; 
lean_inc_ref(x_1);
x_4 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_5 = lean_ctor_get(x_4, 1);
lean_inc_ref(x_5);
lean_dec_ref(x_4);
x_6 = lean_ctor_get(x_5, 1);
lean_inc_ref(x_6);
lean_dec_ref(x_5);
x_7 = lean_ctor_get(x_6, 2);
lean_inc_ref(x_7);
lean_dec_ref(x_6);
x_8 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_1);
lean_closure_set(x_8, 3, x_2);
x_9 = lean_unsigned_to_nat(3u);
x_10 = l_dimension_pow___redArg(x_7, x_8, x_9, x_3);
return x_10;
}
}
LEAN_EXPORT lean_object* l_dimension_volume(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
lean_inc_ref(x_3);
x_6 = l_Ring_toAddGroupWithOne___redArg(x_3);
x_7 = lean_ctor_get(x_6, 1);
lean_inc_ref(x_7);
lean_dec_ref(x_6);
x_8 = lean_ctor_get(x_7, 1);
lean_inc_ref(x_8);
lean_dec_ref(x_7);
x_9 = lean_ctor_get(x_8, 2);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, x_3);
lean_closure_set(x_10, 3, x_4);
x_11 = lean_unsigned_to_nat(3u);
x_12 = l_dimension_pow___redArg(x_9, x_10, x_11, x_5);
return x_12;
}
}
LEAN_EXPORT lean_object* l_dimension_velocity___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
lean_inc_ref(x_1);
x_5 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_5, 0, lean_box(0));
lean_closure_set(x_5, 1, lean_box(0));
lean_closure_set(x_5, 2, x_1);
lean_closure_set(x_5, 3, x_2);
lean_inc_ref(x_1);
x_6 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_6, 0, lean_box(0));
lean_closure_set(x_6, 1, lean_box(0));
lean_closure_set(x_6, 2, x_1);
lean_closure_set(x_6, 3, x_3);
x_7 = l_dimension_div___redArg(x_1, x_5, x_6, x_4);
return x_7;
}
}
LEAN_EXPORT lean_object* l_dimension_velocity(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; 
lean_inc_ref(x_3);
x_7 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_7, 0, lean_box(0));
lean_closure_set(x_7, 1, lean_box(0));
lean_closure_set(x_7, 2, x_3);
lean_closure_set(x_7, 3, x_4);
lean_inc_ref(x_3);
x_8 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_3);
lean_closure_set(x_8, 3, x_5);
x_9 = l_dimension_div___redArg(x_3, x_7, x_8, x_6);
return x_9;
}
}
LEAN_EXPORT lean_object* l_dimension_acceleration___redArg___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_dimension_pow___redArg(x_1, x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_dimension_acceleration___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
lean_inc_ref(x_1);
x_5 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_6 = lean_ctor_get(x_5, 1);
lean_inc_ref(x_6);
lean_dec_ref(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc_ref(x_7);
lean_dec_ref(x_6);
x_8 = lean_ctor_get(x_7, 2);
lean_inc_ref(x_8);
lean_dec_ref(x_7);
lean_inc_ref(x_1);
x_9 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_9, 0, lean_box(0));
lean_closure_set(x_9, 1, lean_box(0));
lean_closure_set(x_9, 2, x_1);
lean_closure_set(x_9, 3, x_2);
lean_inc_ref(x_1);
x_10 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, x_1);
lean_closure_set(x_10, 3, x_3);
x_11 = lean_unsigned_to_nat(2u);
x_12 = lean_alloc_closure((void*)(l_dimension_acceleration___redArg___lam__0), 4, 3);
lean_closure_set(x_12, 0, x_8);
lean_closure_set(x_12, 1, x_10);
lean_closure_set(x_12, 2, x_11);
x_13 = l_dimension_div___redArg(x_1, x_9, x_12, x_4);
return x_13;
}
}
LEAN_EXPORT lean_object* l_dimension_acceleration(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
lean_inc_ref(x_3);
x_7 = l_Ring_toAddGroupWithOne___redArg(x_3);
x_8 = lean_ctor_get(x_7, 1);
lean_inc_ref(x_8);
lean_dec_ref(x_7);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 2);
lean_inc_ref(x_10);
lean_dec_ref(x_9);
lean_inc_ref(x_3);
x_11 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_11, 0, lean_box(0));
lean_closure_set(x_11, 1, lean_box(0));
lean_closure_set(x_11, 2, x_3);
lean_closure_set(x_11, 3, x_4);
lean_inc_ref(x_3);
x_12 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_12, 0, lean_box(0));
lean_closure_set(x_12, 1, lean_box(0));
lean_closure_set(x_12, 2, x_3);
lean_closure_set(x_12, 3, x_5);
x_13 = lean_unsigned_to_nat(2u);
x_14 = lean_alloc_closure((void*)(l_dimension_acceleration___redArg___lam__0), 4, 3);
lean_closure_set(x_14, 0, x_10);
lean_closure_set(x_14, 1, x_12);
lean_closure_set(x_14, 2, x_13);
x_15 = l_dimension_div___redArg(x_3, x_11, x_14, x_6);
return x_15;
}
}
LEAN_EXPORT lean_object* l_dimension_mass__density___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
lean_inc_ref(x_1);
x_5 = lean_alloc_closure((void*)(l_dimension_mass), 5, 4);
lean_closure_set(x_5, 0, lean_box(0));
lean_closure_set(x_5, 1, lean_box(0));
lean_closure_set(x_5, 2, x_1);
lean_closure_set(x_5, 3, x_3);
lean_inc_ref(x_1);
x_6 = lean_alloc_closure((void*)(l_dimension_volume), 5, 4);
lean_closure_set(x_6, 0, lean_box(0));
lean_closure_set(x_6, 1, lean_box(0));
lean_closure_set(x_6, 2, x_1);
lean_closure_set(x_6, 3, x_2);
x_7 = l_dimension_div___redArg(x_1, x_5, x_6, x_4);
return x_7;
}
}
LEAN_EXPORT lean_object* l_dimension_mass__density(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; 
lean_inc_ref(x_3);
x_7 = lean_alloc_closure((void*)(l_dimension_mass), 5, 4);
lean_closure_set(x_7, 0, lean_box(0));
lean_closure_set(x_7, 1, lean_box(0));
lean_closure_set(x_7, 2, x_3);
lean_closure_set(x_7, 3, x_5);
lean_inc_ref(x_3);
x_8 = lean_alloc_closure((void*)(l_dimension_volume), 5, 4);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_3);
lean_closure_set(x_8, 3, x_4);
x_9 = l_dimension_div___redArg(x_3, x_7, x_8, x_6);
return x_9;
}
}
LEAN_EXPORT lean_object* l_dimension_force___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; 
lean_inc_ref(x_1);
x_6 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_7 = lean_ctor_get(x_6, 1);
lean_inc_ref(x_7);
lean_dec_ref(x_6);
x_8 = lean_ctor_get(x_7, 1);
lean_inc_ref(x_8);
lean_dec_ref(x_7);
x_9 = lean_ctor_get(x_8, 2);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
lean_inc_ref(x_1);
x_10 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, x_1);
lean_closure_set(x_10, 3, x_2);
lean_inc_ref(x_1);
x_11 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_11, 0, lean_box(0));
lean_closure_set(x_11, 1, lean_box(0));
lean_closure_set(x_11, 2, x_1);
lean_closure_set(x_11, 3, x_3);
x_12 = lean_unsigned_to_nat(2u);
x_13 = lean_alloc_closure((void*)(l_dimension_acceleration___redArg___lam__0), 4, 3);
lean_closure_set(x_13, 0, x_9);
lean_closure_set(x_13, 1, x_11);
lean_closure_set(x_13, 2, x_12);
lean_inc_ref(x_1);
x_14 = lean_alloc_closure((void*)(l_dimension_div), 6, 5);
lean_closure_set(x_14, 0, lean_box(0));
lean_closure_set(x_14, 1, lean_box(0));
lean_closure_set(x_14, 2, x_1);
lean_closure_set(x_14, 3, x_10);
lean_closure_set(x_14, 4, x_13);
lean_inc_ref(x_1);
x_15 = lean_alloc_closure((void*)(l_dimension_mass), 5, 4);
lean_closure_set(x_15, 0, lean_box(0));
lean_closure_set(x_15, 1, lean_box(0));
lean_closure_set(x_15, 2, x_1);
lean_closure_set(x_15, 3, x_4);
x_16 = l_dimension_mul___redArg(x_1, x_14, x_15, x_5);
return x_16;
}
}
LEAN_EXPORT lean_object* l_dimension_force(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; 
lean_inc_ref(x_3);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_3);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 1);
lean_inc_ref(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_10, 2);
lean_inc_ref(x_11);
lean_dec_ref(x_10);
lean_inc_ref(x_3);
x_12 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_12, 0, lean_box(0));
lean_closure_set(x_12, 1, lean_box(0));
lean_closure_set(x_12, 2, x_3);
lean_closure_set(x_12, 3, x_4);
lean_inc_ref(x_3);
x_13 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_13, 0, lean_box(0));
lean_closure_set(x_13, 1, lean_box(0));
lean_closure_set(x_13, 2, x_3);
lean_closure_set(x_13, 3, x_5);
x_14 = lean_unsigned_to_nat(2u);
x_15 = lean_alloc_closure((void*)(l_dimension_acceleration___redArg___lam__0), 4, 3);
lean_closure_set(x_15, 0, x_11);
lean_closure_set(x_15, 1, x_13);
lean_closure_set(x_15, 2, x_14);
lean_inc_ref(x_3);
x_16 = lean_alloc_closure((void*)(l_dimension_div), 6, 5);
lean_closure_set(x_16, 0, lean_box(0));
lean_closure_set(x_16, 1, lean_box(0));
lean_closure_set(x_16, 2, x_3);
lean_closure_set(x_16, 3, x_12);
lean_closure_set(x_16, 4, x_15);
lean_inc_ref(x_3);
x_17 = lean_alloc_closure((void*)(l_dimension_mass), 5, 4);
lean_closure_set(x_17, 0, lean_box(0));
lean_closure_set(x_17, 1, lean_box(0));
lean_closure_set(x_17, 2, x_3);
lean_closure_set(x_17, 3, x_6);
x_18 = l_dimension_mul___redArg(x_3, x_16, x_17, x_7);
return x_18;
}
}
LEAN_EXPORT lean_object* l_dimension_dynamic__viscocity___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; 
lean_inc_ref(x_1);
x_6 = lean_alloc_closure((void*)(l_dimension_mass), 5, 4);
lean_closure_set(x_6, 0, lean_box(0));
lean_closure_set(x_6, 1, lean_box(0));
lean_closure_set(x_6, 2, x_1);
lean_closure_set(x_6, 3, x_4);
lean_inc_ref(x_1);
x_7 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_7, 0, lean_box(0));
lean_closure_set(x_7, 1, lean_box(0));
lean_closure_set(x_7, 2, x_1);
lean_closure_set(x_7, 3, x_2);
lean_inc_ref(x_1);
x_8 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_1);
lean_closure_set(x_8, 3, x_3);
lean_inc_ref(x_1);
x_9 = lean_alloc_closure((void*)(l_dimension_mul), 6, 5);
lean_closure_set(x_9, 0, lean_box(0));
lean_closure_set(x_9, 1, lean_box(0));
lean_closure_set(x_9, 2, x_1);
lean_closure_set(x_9, 3, x_7);
lean_closure_set(x_9, 4, x_8);
x_10 = l_dimension_div___redArg(x_1, x_6, x_9, x_5);
return x_10;
}
}
LEAN_EXPORT lean_object* l_dimension_dynamic__viscocity(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
lean_inc_ref(x_3);
x_8 = lean_alloc_closure((void*)(l_dimension_mass), 5, 4);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_3);
lean_closure_set(x_8, 3, x_6);
lean_inc_ref(x_3);
x_9 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_9, 0, lean_box(0));
lean_closure_set(x_9, 1, lean_box(0));
lean_closure_set(x_9, 2, x_3);
lean_closure_set(x_9, 3, x_4);
lean_inc_ref(x_3);
x_10 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, x_3);
lean_closure_set(x_10, 3, x_5);
lean_inc_ref(x_3);
x_11 = lean_alloc_closure((void*)(l_dimension_mul), 6, 5);
lean_closure_set(x_11, 0, lean_box(0));
lean_closure_set(x_11, 1, lean_box(0));
lean_closure_set(x_11, 2, x_3);
lean_closure_set(x_11, 3, x_9);
lean_closure_set(x_11, 4, x_10);
x_12 = l_dimension_div___redArg(x_3, x_8, x_11, x_7);
return x_12;
}
}
LEAN_EXPORT lean_object* l_dimension_energy___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; 
lean_inc_ref(x_1);
x_6 = l_Ring_toAddGroupWithOne___redArg(x_1);
x_7 = lean_ctor_get(x_6, 1);
lean_inc_ref(x_7);
lean_dec_ref(x_6);
x_8 = lean_ctor_get(x_7, 1);
lean_inc_ref(x_8);
lean_dec_ref(x_7);
x_9 = lean_ctor_get(x_8, 2);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
lean_inc_ref(x_1);
x_10 = lean_alloc_closure((void*)(l_dimension_mass), 5, 4);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, x_1);
lean_closure_set(x_10, 3, x_4);
lean_inc_ref(x_1);
x_11 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_11, 0, lean_box(0));
lean_closure_set(x_11, 1, lean_box(0));
lean_closure_set(x_11, 2, x_1);
lean_closure_set(x_11, 3, x_2);
x_12 = lean_unsigned_to_nat(2u);
lean_inc_ref(x_9);
x_13 = lean_alloc_closure((void*)(l_dimension_acceleration___redArg___lam__0), 4, 3);
lean_closure_set(x_13, 0, x_9);
lean_closure_set(x_13, 1, x_11);
lean_closure_set(x_13, 2, x_12);
lean_inc_ref(x_1);
x_14 = lean_alloc_closure((void*)(l_dimension_mul), 6, 5);
lean_closure_set(x_14, 0, lean_box(0));
lean_closure_set(x_14, 1, lean_box(0));
lean_closure_set(x_14, 2, x_1);
lean_closure_set(x_14, 3, x_10);
lean_closure_set(x_14, 4, x_13);
lean_inc_ref(x_1);
x_15 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_15, 0, lean_box(0));
lean_closure_set(x_15, 1, lean_box(0));
lean_closure_set(x_15, 2, x_1);
lean_closure_set(x_15, 3, x_3);
x_16 = lean_alloc_closure((void*)(l_dimension_acceleration___redArg___lam__0), 4, 3);
lean_closure_set(x_16, 0, x_9);
lean_closure_set(x_16, 1, x_15);
lean_closure_set(x_16, 2, x_12);
x_17 = l_dimension_div___redArg(x_1, x_14, x_16, x_5);
return x_17;
}
}
LEAN_EXPORT lean_object* l_dimension_energy(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; 
lean_inc_ref(x_3);
x_8 = l_Ring_toAddGroupWithOne___redArg(x_3);
x_9 = lean_ctor_get(x_8, 1);
lean_inc_ref(x_9);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 1);
lean_inc_ref(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_10, 2);
lean_inc_ref(x_11);
lean_dec_ref(x_10);
lean_inc_ref(x_3);
x_12 = lean_alloc_closure((void*)(l_dimension_mass), 5, 4);
lean_closure_set(x_12, 0, lean_box(0));
lean_closure_set(x_12, 1, lean_box(0));
lean_closure_set(x_12, 2, x_3);
lean_closure_set(x_12, 3, x_6);
lean_inc_ref(x_3);
x_13 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_13, 0, lean_box(0));
lean_closure_set(x_13, 1, lean_box(0));
lean_closure_set(x_13, 2, x_3);
lean_closure_set(x_13, 3, x_4);
x_14 = lean_unsigned_to_nat(2u);
lean_inc_ref(x_11);
x_15 = lean_alloc_closure((void*)(l_dimension_acceleration___redArg___lam__0), 4, 3);
lean_closure_set(x_15, 0, x_11);
lean_closure_set(x_15, 1, x_13);
lean_closure_set(x_15, 2, x_14);
lean_inc_ref(x_3);
x_16 = lean_alloc_closure((void*)(l_dimension_mul), 6, 5);
lean_closure_set(x_16, 0, lean_box(0));
lean_closure_set(x_16, 1, lean_box(0));
lean_closure_set(x_16, 2, x_3);
lean_closure_set(x_16, 3, x_12);
lean_closure_set(x_16, 4, x_15);
lean_inc_ref(x_3);
x_17 = lean_alloc_closure((void*)(l_dimension_time), 5, 4);
lean_closure_set(x_17, 0, lean_box(0));
lean_closure_set(x_17, 1, lean_box(0));
lean_closure_set(x_17, 2, x_3);
lean_closure_set(x_17, 3, x_5);
x_18 = lean_alloc_closure((void*)(l_dimension_acceleration___redArg___lam__0), 4, 3);
lean_closure_set(x_18, 0, x_11);
lean_closure_set(x_18, 1, x_17);
lean_closure_set(x_18, 2, x_14);
x_19 = l_dimension_div___redArg(x_3, x_16, x_18, x_7);
return x_19;
}
}
LEAN_EXPORT lean_object* l_dimension_reynolds__number___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
lean_inc_ref(x_4);
lean_inc_ref(x_2);
lean_inc_ref(x_1);
x_6 = lean_alloc_closure((void*)(l_dimension_mass__density), 6, 5);
lean_closure_set(x_6, 0, lean_box(0));
lean_closure_set(x_6, 1, lean_box(0));
lean_closure_set(x_6, 2, x_1);
lean_closure_set(x_6, 3, x_2);
lean_closure_set(x_6, 4, x_4);
lean_inc_ref(x_3);
lean_inc_ref(x_2);
lean_inc_ref(x_1);
x_7 = lean_alloc_closure((void*)(l_dimension_velocity), 6, 5);
lean_closure_set(x_7, 0, lean_box(0));
lean_closure_set(x_7, 1, lean_box(0));
lean_closure_set(x_7, 2, x_1);
lean_closure_set(x_7, 3, x_2);
lean_closure_set(x_7, 4, x_3);
lean_inc_ref(x_1);
x_8 = lean_alloc_closure((void*)(l_dimension_mul), 6, 5);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_1);
lean_closure_set(x_8, 3, x_6);
lean_closure_set(x_8, 4, x_7);
lean_inc_ref(x_2);
lean_inc_ref(x_1);
x_9 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_9, 0, lean_box(0));
lean_closure_set(x_9, 1, lean_box(0));
lean_closure_set(x_9, 2, x_1);
lean_closure_set(x_9, 3, x_2);
lean_inc_ref(x_1);
x_10 = lean_alloc_closure((void*)(l_dimension_mul), 6, 5);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, x_1);
lean_closure_set(x_10, 3, x_8);
lean_closure_set(x_10, 4, x_9);
lean_inc_ref(x_1);
x_11 = lean_alloc_closure((void*)(l_dimension_dynamic__viscocity), 7, 6);
lean_closure_set(x_11, 0, lean_box(0));
lean_closure_set(x_11, 1, lean_box(0));
lean_closure_set(x_11, 2, x_1);
lean_closure_set(x_11, 3, x_2);
lean_closure_set(x_11, 4, x_3);
lean_closure_set(x_11, 5, x_4);
x_12 = l_dimension_div___redArg(x_1, x_10, x_11, x_5);
return x_12;
}
}
LEAN_EXPORT lean_object* l_dimension_reynolds__number(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; 
lean_inc_ref(x_6);
lean_inc_ref(x_4);
lean_inc_ref(x_3);
x_8 = lean_alloc_closure((void*)(l_dimension_mass__density), 6, 5);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_3);
lean_closure_set(x_8, 3, x_4);
lean_closure_set(x_8, 4, x_6);
lean_inc_ref(x_5);
lean_inc_ref(x_4);
lean_inc_ref(x_3);
x_9 = lean_alloc_closure((void*)(l_dimension_velocity), 6, 5);
lean_closure_set(x_9, 0, lean_box(0));
lean_closure_set(x_9, 1, lean_box(0));
lean_closure_set(x_9, 2, x_3);
lean_closure_set(x_9, 3, x_4);
lean_closure_set(x_9, 4, x_5);
lean_inc_ref(x_3);
x_10 = lean_alloc_closure((void*)(l_dimension_mul), 6, 5);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, x_3);
lean_closure_set(x_10, 3, x_8);
lean_closure_set(x_10, 4, x_9);
lean_inc_ref(x_4);
lean_inc_ref(x_3);
x_11 = lean_alloc_closure((void*)(l_dimension_length), 5, 4);
lean_closure_set(x_11, 0, lean_box(0));
lean_closure_set(x_11, 1, lean_box(0));
lean_closure_set(x_11, 2, x_3);
lean_closure_set(x_11, 3, x_4);
lean_inc_ref(x_3);
x_12 = lean_alloc_closure((void*)(l_dimension_mul), 6, 5);
lean_closure_set(x_12, 0, lean_box(0));
lean_closure_set(x_12, 1, lean_box(0));
lean_closure_set(x_12, 2, x_3);
lean_closure_set(x_12, 3, x_10);
lean_closure_set(x_12, 4, x_11);
lean_inc_ref(x_3);
x_13 = lean_alloc_closure((void*)(l_dimension_dynamic__viscocity), 7, 6);
lean_closure_set(x_13, 0, lean_box(0));
lean_closure_set(x_13, 1, lean_box(0));
lean_closure_set(x_13, 2, x_3);
lean_closure_set(x_13, 3, x_4);
lean_closure_set(x_13, 4, x_5);
lean_closure_set(x_13, 5, x_6);
x_14 = l_dimension_div___redArg(x_3, x_12, x_13, x_7);
return x_14;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_DimensionalAnalysis_Basic(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_DimensionalAnalysis_Dimensions(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_DimensionalAnalysis_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
